import Conjectures.Bsd.ClosureApexGateW28Reserve.AGOrd
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGHost
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase29
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Housing.Cell -/
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind Set


namespace Env.Valid
variable {e : Env} (v : e.Valid)
include v

lemma md_inv : (e.d:ℝ)^2 ≤ e.s⁻¹ :=
  by rw [← one_div,le_div_iff₀ v.s_pos]; exact v.s_hi

lemma md_large : 1000000 ≤ e.s⁻¹ :=
  le_trans (by nlinarith only [v.d_lo]) v.md_inv

lemma md_s : e.s ≤ 1 / 1000000 := by
  rw [one_div]
  exact le_inv_of_le_inv₀ (by norm_num) v.md_large

lemma md_one : e.s ≤ 1 := v.md_s.trans (by norm_num)

lemma md_pow {k j : ℕ} (h : j ≤ k) : e.s^k ≤ e.s^j :=
  pow_le_pow_of_le_one v.s_pos.le v.md_one h

lemma md_pow_one (k : ℕ) : e.s^k ≤ 1 := pow_le_one₀ v.s_pos.le v.md_one

lemma md_succ {k j : ℕ} (h : j < k) {c : ℝ} (hc : c ≤ 1000000) :
    c*e.s^k ≤ e.s^j := by
  have a := mul_le_mul_of_nonneg_right (hc.trans v.md_large) (pow_pos v.s_pos k).le
  exact a.trans ((inv_mul_le_iff₀ v.s_pos).mpr (by rw [← pow_succ']; exact v.md_pow h))

lemma md_dim {k j : ℕ} (h : j < k) :
    (10*e.d + 100)*e.s^k ≤ e.s^j := by
  have a := mul_le_mul_of_nonneg_right
    ((show 10*e.d + 100 ≤ (e.d:ℝ)^2 by nlinarith only [v.d_lo]).trans v.md_inv) (pow_pos v.s_pos k).le
  exact a.trans ((inv_mul_le_iff₀ v.s_pos).mpr (by rw [← pow_succ']; exact v.md_pow h))

lemma md_i : 1 ≤ e.s⁻¹ := le_trans (by norm_num) v.md_large

lemma md_z : e.s⁻¹ ^ 1000 ≤ e.zmin := by
  rw [inv_pow,← one_div]
  exact v.z_lo

lemma md_M : (e.d:ℝ)^2 ≤ e.M :=
  v.md_inv.trans ((le_self_pow₀ v.md_i (by decide)).trans (v.md_z.trans v.m_lo))

lemma md_dM : (e.d:ℝ) ≤ e.M :=
  (le_self_pow₀ (le_trans (by norm_num) v.d_lo) (by decide)).trans v.md_M

lemma md_big : 1000 ≤ e.M := v.d_lo.trans v.md_dM

lemma md_M1 : 1 ≤ e.M := le_trans (by norm_num) v.md_big

lemma md_eps : e.M^10 ≤ e.eps⁻¹ :=
  by rw [← one_div,le_div_iff₀ v.eps_pos,mul_comm]; exact v.eps_hi

lemma md_eps2 : 2*e.M ≤ e.eps⁻¹ := by
  apply le_trans _ v.md_eps
  apply le_trans _ (pow_le_pow_right₀ v.md_M1 (by decide : 2 ≤ (10:ℕ)))
  nlinarith only [v.md_big]

lemma md_epsM : e.eps ≤ 1/e.M := by
  rw [one_div]
  exact le_inv_of_le_inv₀ v.M_pos ((le_self_pow₀ v.md_M1 (by decide)).trans v.md_eps)

lemma md_eps1 : e.eps ≤ 1 :=
  v.md_epsM.trans ((div_le_one v.M_pos).mpr v.md_M1)

lemma md_dust : e.dust ≤ 1 := v.md_pow_one 1000

lemma md_tag : 2*(e.d:ℝ) ≤ e.s⁻¹ ^ 10 :=
  (le_trans (by nlinarith only [v.d_lo]) v.md_inv).trans (le_self_pow₀ v.md_i (by decide))

lemma md_sqrt : Real.sqrt e.d ≤ e.M := by
  apply le_of_sq_le_sq _ v.M_pos.le
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact v.md_dM.trans (le_self_pow₀ v.md_M1 (by decide))

set_option maxRecDepth 8192 in
lemma md_extent : e.s⁻¹ ^ 500 + e.dust ≤ e.zmin := by
  have b := le_self_pow₀ v.md_i (by decide : (500:ℕ) ≠ 0)
  have k := pow_le_pow_right₀ v.md_i (by decide : 501 ≤ (1000:ℕ))
  rw [pow_succ] at k
  linarith only [v.md_dust,v.md_z,b,v.md_i,k,
    mul_le_mul_of_nonneg_left (show 2 ≤ e.s⁻¹ from le_trans (by norm_num) v.md_large)
      (pow_pos (inv_pos.mpr v.s_pos) 500).le]

set_option maxRecDepth 8192 in
lemma md_radius {z : ℝ} (hz : e.s^50*e.zmin ≤ z) :
    2 * e.s⁻¹^10 ≤ e.s^500*z := by
  have a := mul_le_mul_of_nonneg_left hz (pow_pos v.s_pos 500).le
  apply le_trans _ a
  rw [← mul_assoc,← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left v.md_z (pow_pos v.s_pos _).le)
  rw [show 1000 = (500+50)+450 by decide, pow_add e.s⁻¹ (500+50) 450,inv_pow e.s (500+50),
    ← mul_assoc,mul_inv_cancel₀ (pow_pos v.s_pos _).ne',one_mul]
  exact (mul_le_mul_of_nonneg_right (le_trans (by norm_num) v.md_large)
    (pow_pos (inv_pos.mpr v.s_pos) 10).le).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ v.md_i (by decide))

lemma md_e1000 : e.eps ≤ e.s^1000 := by
  apply v.md_epsM.trans
  rw [one_div]
  apply inv_le_of_inv_le₀ (pow_pos v.s_pos _)
  rw [← inv_pow]
  exact v.md_z.trans v.m_lo

lemma md_e_small : e.eps ≤ 1/2 :=
  v.md_epsM.trans ((div_le_div_of_nonneg_left zero_le_one (by norm_num) v.md_big).trans (by norm_num))

lemma md_slack : 2 * e.s^10 + e.eps / e.s ≤ e.s^8 := by
  have a : e.eps / e.s ≤ e.s^10 := (div_le_iff₀ v.s_pos).mpr (by
    rw [← pow_succ]; exact v.md_e1000.trans (v.md_pow (by decide)))
  linarith only [a,v.md_succ (by decide : 8 < 10) (by norm_num : (3:ℝ) ≤ 1000000)]

lemma md_gap : 2*e.delta ≤ e.eps*e.s^10 := by
  unfold Env.delta
  linarith only [mul_le_mul_of_nonneg_left
    (v.md_succ (by decide : 10 < 20) (by norm_num : (2:ℝ) ≤ 1000000)) v.eps_pos.le]

set_option maxRecDepth 8192 in
lemma md_epsM_s : e.eps*e.M ≤ e.s^1000 := by
  have h : e.M^2 ≤ e.eps⁻¹ := (pow_le_pow_right₀ v.md_M1 (by decide : 2 ≤ (10:ℕ))).trans v.md_eps
  rw [← one_div,le_div_iff₀ v.eps_pos] at h
  have a : e.eps*e.M ≤ 1/e.M := (le_div_iff₀ v.M_pos).mpr (by linarith only [h])
  apply a.trans
  rw [one_div]
  have u := inv_anti₀ (pow_pos (inv_pos.mpr v.s_pos) 1000) (v.md_z.trans v.m_lo)
  simpa [inv_pow] using u

end Env.Valid

theorem zoneOf_eq {ι : Type} [Fintype ι] {P : Mom ι → Prop} {K : Sector ι}
    (h : ∀ p, p ∈ K.cone ↔ P p) :
    zoneOf P = K := by
  have hz : ∀ p, p ∈ (zoneOf P).cone ↔ P p := by
    have g : ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔ P p := ⟨K,h⟩
    unfold zoneOf
    rw [dite_eq_left g]
    exact g.choose_spec
  apply SetLike.ext
  intro s
  rw [← Sector.dir_mem_cone, hz, ← h, Sector.dir_mem_cone]

def Cell.center {d} (x : Cell d) : Slope (Axis d) := Sum.elim x.box.c x.tag

def Cell.width (e : Env) (x : Cell e.d) (t : ℝ := 0) : Axis e.d → ℝ :=
  Sum.elim x.box.w (fun _ => (1-t)*e.eps)

variable {e : Env} {x : Cell e.d} {p : Momentum e.d} {s t : ℝ}

theorem cellCone_iff :
    CellCone e x p t ↔ 0 ≤ p none ∧
      ∀ i, |p (some i) - p none * x.center i| ≤ p none * x.width e t i / 2 := by
  simp only [mul_div_assoc]
  constructor
  · intro h
    exact ⟨h.r0, fun | .inl i => h.ball i | .inr i => h.tags i⟩
  · exact fun h => ⟨h.1, fun i => h.2 (.inr i), fun i => h.2 (.inl i)⟩

namespace Cell.Solid
variable (h : x.Solid) (v : e.Valid) (ht : t < 1)
include h v ht

theorem width_pos (i) : 0 < x.width e t i := by
  cases i with
  | inl i => exact h i
  | inr i => exact mul_pos (sub_pos.mpr ht) v.eps_pos

theorem sector :
    (cellSector e x t : Set (Slope (Axis e.d))) = rect x.center (x.width e t) := by
  have eq : cellSector e x t = Sector.ofRect x.center _ (h.width_pos v ht) := by
    apply zoneOf_eq
    intro q
    exact (Sector.cone_rect (Sector.coe_ofRect ..)).trans cellCone_iff.symm
  rw [eq, Sector.coe_ofRect]

theorem mem_sector {q : Slope (Axis e.d)} :
    q ∈ cellSector e x t ↔ ∀ i, |q i - x.center i| ≤ x.width e t i / 2 :=
  SetLike.mem_coe.symm.trans (Set.ext_iff.mp (h.sector v ht) q)

theorem center_mem : x.center ∈ cellSector e x t := by
  rw [h.mem_sector v ht]
  intro i
  rw [sub_self, abs_zero]
  exact div_nonneg (h.width_pos v ht i).le zero_le_two

theorem cone : p ∈ (cellSector e x t).cone ↔ CellCone e x p t :=
  (Sector.cone_rect (h.sector v ht)).trans cellCone_iff.symm

theorem volume :
    MeasureTheory.volume.real (cellSector e x t : Set (Slope (Axis e.d))) =
      x.box.vol * ((1-t)*e.eps)^6 := by
  rw [h.sector v ht, volume_rect _ _ (fun i => (h.width_pos v ht i).le)]
  simp [Axis, Cell.width, Rect.vol, Tag, Fintype.prod_sum_type]

end Cell.Solid

theorem CellCone.of_core (hp : CellCone e (x.core s) p t)
    (h : x.Solid) (v : e.Valid) (hs : 0 ≤ s) {u : ℝ} (htu : u ≤ t) :
    CellCone e x p u := by
  refine ⟨hp.r0, fun i => (hp.tags i).trans ?_, fun i => (hp.ball i).trans ?_⟩
  · have := hp.r0
    have := v.eps_pos
    gcongr
  · have := hp.r0
    gcongr
    change (1-s) * _ ≤ x.box.w i
    exact mul_le_of_le_one_left (h i).le (by linarith [hs])

theorem Cell.Solid.core_le (h : x.Solid) (v : e.Valid)
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    cellSector e (x.core s) t ≤ cellSector e x := by
  intro q hq
  rw [← Sector.dir_mem_cone] at hq ⊢
  rw [(h.core hs.2).cone v ht.2] at hq
  exact (h.cone v zero_lt_one).mpr (hq.of_core h v hs.1 ht.1)

namespace GoodCell

variable (hx : GoodCell e x) (v : e.Valid)
include hx v

theorem sector :
    (cellSector e x : Set (Slope (Axis e.d))) = rect x.center (x.width e 0) :=
  (hx.solid v).sector v zero_lt_one

theorem cone : p ∈ (cellSector e x).cone ↔ CellCone e x p :=
  (hx.solid v).cone v zero_lt_one

theorem guard_cone : p ∈ (cellSector e x e.guard).cone ↔ CellCone e x p e.guard :=
  (hx.solid v).cone v v.guard_lt

theorem guard_le : cellSector e x e.guard ≤ cellSector e x := by
  simpa only [Cell.core_zero] using
    (hx.solid v).core_le v ⟨le_refl _, zero_lt_one⟩ ⟨v.guard_pos.le, v.guard_lt⟩

variable {q : Slope (Axis e.d)}

theorem center_mem : x.center ∈ cellSector e x :=
  (hx.solid v).center_mem v zero_lt_one

theorem mem_ball (hq : q ∈ cellSector e x) (i) :
    |q (.inl i) - x.box.c i| ≤ x.box.w i / 2 :=
  ((hx.solid v).mem_sector v zero_lt_one).mp hq (.inl i)

theorem mem_tag (hq : q ∈ cellSector e x) (i) :
    |q (.inr i) - x.tag i| ≤ e.eps / 2 := by
  simpa [Cell.width, Cell.center] using
    ((hx.solid v).mem_sector v zero_lt_one).mp hq (.inr i)

theorem slope_tag (hq : q ∈ cellSector e x) (i) : |q (.inr i)| ≤ 2 * e.d := by
  have he : e.eps ≤ 1 := by exact v.md_eps1
  rw [abs_le]; constructor <;> linarith only [(abs_le.mp (hx.mem_tag v hq i)).1,
    (abs_le.mp (hx.mem_tag v hq i)).2,(abs_le.mp (hx.tag_bdd i)).1,(abs_le.mp (hx.tag_bdd i)).2,he,v.d_lo]

theorem slope_ball (hq : q ∈ cellSector e x) (i) : |q (.inl i) - x.z| ≤ 2 * e.dust := by
  rw [abs_le]; constructor <;> linarith only [(abs_le.mp (hx.mem_ball v hq i)).1,
    (abs_le.mp (hx.mem_ball v hq i)).2,(abs_le.mp (hx.near i)).1,(abs_le.mp (hx.near i)).2,hx.hi i]

theorem slope_all (hq : q ∈ cellSector e x) (i) : |q i| ≤ 2 * e.M := by
  cases i with
  | inl i =>
    have hd : 2 * e.dust ≤ e.M := by linarith only [v.md_dust,v.md_big]
    rw [abs_le]; constructor <;> linarith only [hd,(abs_le.mp (hx.slope_ball v hq i)).1,
      (abs_le.mp (hx.slope_ball v hq i)).2,hx.z_hi,hx.z_pos v]
  | inr i => exact (hx.slope_tag v hq i).trans (by linarith only [v.md_dM])

theorem center_far : ∃ i, e.s⁻¹ ^ 500 ≤ x.center i := by
  let j : Fin e.d := ⟨0,v.d_pos⟩
  refine ⟨.inl j, ?_⟩
  change _ ≤ x.box.c j
  linarith only [v.md_extent,(abs_le.mp (hx.near j)).1,hx.z_lo]

theorem center_bdd (i) : |x.center i| ≤ e.eps⁻¹ := by
  exact (hx.slope_all v (hx.center_mem v) i).trans v.md_eps2

theorem width_range (i) : x.width e 0 i ∈ Icc e.eps 1 := by
  cases i with
  | inl i =>
    change x.box.w i ∈ _
    constructor
    · exact v.md_epsM.trans (hx.lo i)
    · exact (hx.hi i).trans v.md_dust
  | inr i =>
    simp [Cell.width]
    exact v.md_eps1

theorem apart {y : Cell e.d} (hy : GoodCell e y) (ha : x.box.Apart y.box) :
    Disjoint (interior (cellSector e x : Set (Slope (Axis e.d))))
      (interior (cellSector e y : Set (Slope (Axis e.d)))) := by
  obtain ⟨i,h⟩ := ha
  rw [hx.sector v, hy.sector v, Set.disjoint_left]
  intro r h₁ h₂
  replace h₁ : |r (.inl i) - x.box.c i| < x.box.w i / 2 :=
    rect_interior.mp h₁ (.inl i)
  replace h₂ : |r (.inl i) - y.box.c i| < y.box.w i / 2 :=
    rect_interior.mp h₂ (.inl i)
  exact (not_lt_of_ge h) (abs_lt.mpr (by
    constructor <;> linarith only [(abs_lt.mp h₁).1,(abs_lt.mp h₁).2,
      (abs_lt.mp h₂).1,(abs_lt.mp h₂).2]))

end GoodCell

end OAI.NumberTheory.EllipticRank.Housing
end
end

/- OAI.NumberTheory.EllipticRank.Housing.Ratio -/
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

structure Up (a x y : ℝ) : Prop where
  left : 0 ≤ x
  bound : x ≤ Real.exp a * y

structure Close (a x y : ℝ) : Prop where
  up : Up a x y
  down : Up a y x

variable {a b x y z x' y' : ℝ}

namespace Up

theorem right (h : Up a x y) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (h.left.trans h.bound) (Real.exp_pos _)

theorem lower (h : Up a x y) : (1 - a) * x ≤ y := by
  calc
    _ ≤ Real.exp (-a) * x :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-a)]) h.left
    _ ≤ _ := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact h.bound

theorem upper (h : Up a x y) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b/2) :
    x ≤ (1 + b) * y := by
  have : 1 ≤ (1+b)*(1-a) := by nlinarith [mul_le_mul_of_nonneg_left ha hb]
  linarith only [mul_le_mul_of_nonneg_right this h.left,
    mul_le_mul_of_nonneg_left h.lower (show 0 ≤ 1+b by positivity)]

theorem widen (h : Up a x y) (hab : a ≤ b) : Up b x y :=
  ⟨h.left, h.bound.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) h.right)⟩

theorem of_le (hx : 0 ≤ x) (hle : x ≤ y) : Up 0 x y :=
  ⟨hx, by simpa⟩

theorem of_linear (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x ≤ (1+a)*y) : Up a x y :=
  ⟨hx, hle.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) hy)⟩

theorem refl (hx : 0 ≤ x) : Up 0 x x := of_le hx le_rfl

theorem trans (h : Up a x y) (g : Up b y z) : Up (a+b) x z :=
  ⟨h.left, by
    rw [Real.exp_add, mul_assoc]
    exact h.bound.trans (mul_le_mul_of_nonneg_left g.bound (Real.exp_pos _).le)⟩

theorem trans_le (h : Up a x y) (g : y ≤ z) : Up a x z := add_zero a ▸ h.trans (of_le h.right g)

theorem of_left (h : Up a x y) (hx' : 0 ≤ x') (g : x' ≤ x) : Up a x' y :=
  ⟨hx', g.trans h.bound⟩

theorem mul (h : Up a x y) (g : Up b x' y') : Up (a+b) (x*x') (y*y') :=
  ⟨mul_nonneg h.left g.left, by
    rw [Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul h.bound g.bound g.left (h.left.trans h.bound)⟩

theorem mul_right (h : Up a x y) (hz : 0 ≤ z) : Up a (x*z) (y*z) := add_zero a ▸ h.mul (refl hz)

theorem mul_left (h : Up a x y) (hz : 0 ≤ z) : Up a (z*x) (z*y) :=
  zero_add a ▸ (refl hz).mul h

theorem add (h : Up a x y) (g : Up a x' y') : Up a (x+x') (y+y') :=
  ⟨add_nonneg h.left g.left, by rw [mul_add]; exact add_le_add h.bound g.bound⟩

theorem pow (h : Up a x y) (n : ℕ) : Up (n*a) (x^n) (y^n) :=
  ⟨pow_nonneg h.left _, by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ h.left h.bound n⟩

theorem pos (h : Up a x y) (hx : 0 < x) : 0 < y :=
  pos_of_mul_pos_right (hx.trans_le h.bound) (Real.exp_pos _).le

theorem inv (h : Up a x y) (hx : 0 < x) : Up a y⁻¹ x⁻¹ :=
  ⟨inv_nonneg.mpr h.right, by
    rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_le_iff₀ (h.pos hx), mul_comm]
    exact h.bound⟩

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, Up a (f i) (g i)) :
    Up a (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨Finset.sum_nonneg fun i hi => (h i hi).left, by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).bound⟩

end Up

namespace Close

theorem refl (hx : 0 ≤ x) : Close 0 x x := ⟨.refl hx, .refl hx⟩

theorem symm (h : Close a x y) : Close a y x := ⟨h.down, h.up⟩

theorem trans (h : Close a x y) (g : Close b y z) : Close (a+b) x z :=
  ⟨h.up.trans g.up, by rw [add_comm]; exact g.down.trans h.down⟩

theorem widen (h : Close a x y) (hab : a ≤ b) : Close b x y :=
  ⟨h.up.widen hab, h.down.widen hab⟩

theorem of_abs (hy : 0 ≤ y) (ha : 0 ≤ a) (ha' : a ≤ 1) (h : |x-y| ≤ a/2*y) :
    Close a x y := by
  have : y/2 ≤ x := by linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_right ha' hy]
  exact ⟨.of_linear (by linarith) hy (by linarith only [(abs_le.mp h).2,mul_nonneg ha hy]), .of_linear hy (by linarith) (by linarith only [(abs_le.mp h).1,mul_le_mul_of_nonneg_left this ha])⟩

theorem of_unit (ha : a ≤ 1) (h : |x-1| ≤ a/2) : Close a x 1 :=
  of_abs zero_le_one (by linarith [abs_nonneg (x-1)]) ha (by simpa)

theorem abs (h : Close a x y) (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : a ≤ b/2) :
    |x-y| ≤ b*y := by
  rw [abs_le]; constructor <;> linarith only [h.up.upper hb hb' ha,
    (h.down.widen (show a ≤ b by linarith)).lower]

theorem mul (h : Close a x y) (g : Close b x' y') : Close (a+b) (x*x') (y*y') :=
  ⟨h.up.mul g.up, h.down.mul g.down⟩

theorem mul_right (h : Close a x y) (hz : 0 ≤ z) : Close a (x*z) (y*z) :=
  ⟨h.up.mul_right hz, h.down.mul_right hz⟩

theorem mul_left (h : Close a x y) (hz : 0 ≤ z) : Close a (z*x) (z*y) :=
  ⟨h.up.mul_left hz, h.down.mul_left hz⟩

theorem pow (h : Close a x y) (n : ℕ) : Close (n*a) (x^n) (y^n) :=
  ⟨h.up.pow n, h.down.pow n⟩

theorem inv (h : Close a x y) : Close a x⁻¹ y⁻¹ := by
  rcases h.up.left.eq_or_lt with hx | hx
  · have hy : 0 = y :=
      h.down.left.antisymm (by simpa [←hx] using h.down.bound)
    rw [←hx, ←hy, inv_zero]
    exact ⟨⟨le_rfl, by simp⟩, ⟨le_rfl, by simp⟩⟩
  exact ⟨h.down.inv (h.up.pos hx), h.up.inv hx⟩

theorem div (h : Close a x y) (g : Close b x' y') : Close (a+b) (x/x') (y/y') := by
  simpa only [div_eq_mul_inv] using h.mul g.inv

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, Close a (f i) (g i)) :
    Close a (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨.sum fun i hi => (h i hi).up, .sum fun i hi => (h i hi).down⟩

end Close
end OAI.NumberTheory.EllipticRank.Housing
end
end

/- OAI.NumberTheory.EllipticRank.Housing.Mass -/
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind MeasureTheory Set

@[simp] theorem axis_card (d : ℕ) : Fintype.card (Axis d) = d+6 := by
  simp [Axis, Tag]

@[simp] theorem axis_dim (d : ℕ) : dim (Axis d) = d+7 := by
  simp [dim, Nat.add_assoc]

variable {e : Env} {x : Cell e.d} {p : Momentum e.d} {z : ℝ}

theorem radius_abs (v : e.Valid) (hz : e.s ^ 50 * e.zmin ≤ z)
    (hb : ∀ i, |p (some (.inl i)) - z| ≤ e.s⁻¹ ^ 10)
    (ht : ∀ i, |p (some (.inr i))| ≤ e.s⁻¹ ^ 10)
    (hn : |p none| ≤ e.s⁻¹ ^ 10) :
    |radius p - Real.sqrt e.d * z| ≤ e.s ^ 500 * (Real.sqrt e.d * z) := by
  let c : Momentum e.d
    | none => 0
    | some (.inl _) => z
    | some (.inr _) => 0
  have hz0 : 0 < z := by exact (mul_pos (pow_pos v.s_pos _) v.z_pos).trans_le hz
  have he : radius c = Real.sqrt e.d * z := by
    have hs : radius c ^ 2 = e.d * z ^ 2 := by
      simp [radius_sq, Fintype.sum_option, Axis, Fintype.sum_sum_type, c]
    apply (sq_eq_sq₀ (radius_nonneg c) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hs]
  rw [←he]
  have h : |radius p - radius c| ≤ radius (p - c) :=
    abs_norm_sub_norm_le (WithLp.toLp 2 p) (WithLp.toLp 2 c)
  apply h.trans
  rw [he]
  have hsq : radius (p - c) ^ 2 ≤ (e.d+7) * (e.s⁻¹ ^ 10)^2 := by
    rw [radius_sq]
    calc
      _ ≤ ∑ _ : Option (Axis e.d), (e.s⁻¹ ^ 10)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        cases i with
        | none => simpa [c] using hn
        | some i =>
          cases i with
          | inl i => exact hb i
          | inr i => simpa [c] using ht i
      _ = _ := by simp [add_assoc]
  have hs := v.s_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply hsq.trans
  have hd : (e.d:ℝ)+7 ≤ 4*e.d := by linarith only [v.d_lo]
  rw [mul_left_comm, mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
  rw [mul_comm 4, mul_assoc,show (4:ℝ) = 2^2 by norm_num,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (v.md_radius hz) 2) (Nat.cast_nonneg _)

theorem GoodCell.radius (hx : GoodCell e x) (v : e.Valid)
    {q : Slope (Axis e.d)} (hq : q ∈ cellSector e x) :
    |Wind.radius (dir q) - Real.sqrt e.d * x.z| ≤ e.s ^ 500 * (Real.sqrt e.d * x.z) := by
  apply radius_abs v
  · exact (mul_le_of_le_one_left v.z_pos.le (v.md_pow_one _)).trans hx.z_lo
  · intro i; rw [dir_some]; exact (hx.slope_ball v hq i).trans ((show 2*e.dust ≤ 2*e.d by linarith only [v.md_dust,v.d_lo]).trans v.md_tag)
  · intro i; rw [dir_some]; exact (hx.slope_tag v hq i).trans v.md_tag
  · rw [dir_none]; simpa using one_le_pow₀ (n := 10) v.md_i

def Env.factor (e : Env) : ℝ := dens (Axis e.d) (Real.sqrt e.d) * e.eps^6

theorem Env.Valid.factor_pos (v : e.Valid) : 0 < e.factor :=
  mul_pos (dens_pos _ (Real.sqrt_pos.mpr v.d_real_pos)) (pow_pos v.eps_pos _)
theorem factor_eq (e : Env) (z V : ℝ) :
    e.factor * (V / z ^ (e.d+8)) =
      dens (Axis e.d) (Real.sqrt e.d * z) * (V * e.eps^6) := by
  unfold Env.factor dens
  rw [axis_dim, mul_pow]
  simp only [Nat.add_assoc, div_eq_mul_inv, mul_inv_rev]
  ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
theorem dens_close (v : e.Valid) {r R : ℝ} (h : |r-R| ≤ e.s^500 * R) :
    Close (e.s^498) (dens (Axis e.d) r) (dens (Axis e.d) R) := by
  have hc : Close (e.s^499) r R := by
    have hR := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) (pow_pos v.s_pos 500)
    refine Close.of_abs hR (pow_nonneg v.s_pos.le _) (v.md_pow_one _) (h.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (by linarith only [v.md_succ (by decide : 499 < 500) (by norm_num : (2:ℝ) ≤ 1000000)]) hR
  unfold dens
  rw [axis_dim, div_eq_mul_inv, div_eq_mul_inv]
  exact ((hc.pow _).inv.mul_left (normalizer_nonneg _)).widen (by
    push_cast; linarith only [v.md_dim (by decide : 498 < 499),
    mul_nonneg v.d_real_pos.le (pow_pos v.s_pos 499).le,pow_pos v.s_pos 499])

private theorem mass_of_close {ι : Type} [Fintype ι] (K : Sector ι) {a M : ℝ}
    (h : ∀ q ∈ K,
      Close a (dens ι (radius (dir q)) * volume.real (K : Set (Slope ι))) M) :
    Close a K.mass M := by
  have hr : ContinuousOn (fun q => radius (dir q)) (K : Set (Slope ι)) :=
    (continuous_radius.comp continuous_dir).continuousOn
  have hp (q : Slope ι) := zero_lt_one.trans_le (one_le_radius_dir q)
  constructor
  · obtain ⟨q,hq,l⟩ := K.compact.exists_isMinOn K.nonempty hr
    exact (h q hq).up.of_left K.mass_pos.le (angular_upper K.compact.measurableSet
      K.compact.measure_lt_top.ne _ (hp q) (fun _ g => l g))
  · obtain ⟨q,hq,u⟩ := K.compact.exists_isMaxOn K.nonempty hr
    exact (h q hq).down.trans_le (angular_lower K.compact.measurableSet
      _ (hp q) (fun _ g => u g))

namespace GoodCell

variable (hx : GoodCell e x) (v : e.Valid)
include hx v

theorem mass_close : Close (e.s^498) (cellSector e x).mass (e.factor * x.payload) := by
  apply mass_of_close
  intro q hq
  rw [Cell.payload, factor_eq, (hx.solid v).volume v zero_lt_one, sub_zero, one_mul]
  exact (dens_close v (hx.radius v hq)).mul_right
    (mul_nonneg (hx.vol_pos v).le (pow_pos v.eps_pos _).le)

theorem mass :
    |(cellSector e x).mass - e.factor * x.payload| ≤ e.s^490 * (e.factor * x.payload) :=
  (hx.mass_close v).abs (pow_pos v.s_pos _).le (by exact v.md_pow_one _) (by linarith only [v.md_succ (by decide : 490 < 498) (by norm_num : (2:ℝ) ≤ 1000000)])
theorem core_mass {s t : ℝ} (hs : s ∈ Icc (0:ℝ) e.guard) (ht : t ∈ Icc (0:ℝ) e.guard) :
    (1 - e.s^3) * (cellSector e x).mass ≤ (cellSector e (x.core s) t).mass := by
  have hs' := hs.2.trans_lt v.guard_lt
  have ht' := ht.2.trans_lt v.guard_lt
  have hclose :
      Close (e.s ^ 4) (cellSector e (x.core s) t).mass (e.factor * x.payload) := by
    apply mass_of_close
    intro q hq
    have hc := dens_close v (hx.radius v
      ((hx.solid v).core_le v ⟨hs.1,hs'⟩ ⟨ht.1,ht'⟩ hq))
    have tr {t : ℝ} (h : t ∈ Icc (0:ℝ) e.guard) : Close (2 * e.guard) (1-t) 1 :=
      .of_unit (by linarith only [v.md_succ (by decide : 0 < 5) (by norm_num : (2:ℝ) ≤ 1000000), show e.guard = e.s^5 from rfl, pow_zero e.s]) (by rw [abs_le]; constructor <;> linarith only [h.1,h.2])
    rw [Cell.payload, factor_eq, ((hx.solid v).core hs').volume v ht']
    change Close _ (_ * ((x.box.core s).vol * _)) _
    rw [Rect.core_vol]
    have H := hc.mul ((((tr hs).pow e.d).mul_right (hx.vol_pos v).le).mul
      (((tr ht).mul_right v.eps_pos.le).pow 6))
    rw [one_pow, one_mul, one_mul] at H
    exact H.widen (by
      unfold Env.guard; norm_num; linarith only [v.md_dim (by decide : 4 < 5),v.md_pow (by decide : 5 ≤ 498),
      mul_nonneg v.d_real_pos.le (pow_pos v.s_pos 5).le,pow_pos v.s_pos 5])
  exact (((hx.mass_close v).up.trans hclose.down).widen (by linarith only [v.md_pow (by decide : 4 ≤ 498),v.md_succ (by decide : 3 < 4) (by norm_num : (2:ℝ) ≤ 1000000)])).lower

theorem guard_mass : (1 - e.s^3) * (cellSector e x).mass ≤ (cellSector e x e.guard).mass := by
  simpa only [Cell.core_zero] using
    hx.core_mass v ⟨le_refl _, v.guard_pos.le⟩ ⟨v.guard_pos.le, le_refl _⟩

theorem mass_lower (h : e.M ^ (100000 * e.d) ≤ e.eps⁻¹) :
    e.eps^100 ≤ (cellSector e x).mass := by
  have powest {a : ℝ} {n : ℕ} (ha : 0 < a) (ham : a ≤ e.M) (hn : n ≤ 100000*e.d) :
      0 < a^n ∧ a^n ≤ e.eps⁻¹ :=
    ⟨pow_pos ha _, (pow_le_pow_left₀ ha.le ham _).trans
      ((pow_le_pow_right₀ (by exact v.md_M1) hn).trans h)⟩
  have hplus : e.d+8 ≤ 100000*e.d := by have := v.d_pos; omega
  have hz := powest (hx.z_pos v) hx.z_hi hplus
  have hw : e.eps ≤ x.box.vol := by
    have hprod : (e.M^e.d)⁻¹ ≤ x.box.vol := by
      rw [←inv_pow, ←one_div]
      simpa [Rect.vol] using
        Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (one_div_pos.mpr v.M_pos).le)
          (fun i _ => hx.lo i)
    apply le_trans _ hprod
    exact le_inv_of_le_inv₀ (pow_pos v.M_pos _) (powest v.M_pos le_rfl (Nat.le_add_right e.d 8 |>.trans hplus)).2
  have hp : e.eps^2 ≤ x.payload := by
    rw [Cell.payload,div_eq_mul_inv,sq]
    exact mul_le_mul hw (le_inv_of_le_inv₀ hz.1 hz.2) v.eps_pos.le (v.eps_pos.le.trans hw)
  have hn : e.eps ≤ normalizer (e.d+7) := by
    apply le_trans _ (normalizer_lower _)
    rw [one_div, inv_pow]
    have hten := powest (a := 10) (by norm_num) (by linarith only [v.md_big]) hplus
    change e.eps ≤ (10^(e.d+8))⁻¹
    exact le_inv_of_le_inv₀ hten.1 hten.2
  have hf : e.eps^8 ≤ e.factor := by
    have hr := powest (Real.sqrt_pos.mpr v.d_real_pos) (by exact v.md_sqrt) hplus
    rw [Env.factor, dens, axis_dim]
    change e.eps^8 ≤ _ / _ ^ (e.d+8) * _
    rw [div_eq_mul_inv,show 8 = 2+6 by decide,pow_add e.eps,sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hn (le_inv_of_le_inv₀ hr.1 hr.2) v.eps_pos.le (v.eps_pos.le.trans hn))
      (pow_pos v.eps_pos _).le
  apply le_trans _ (hx.mass_close v).down.lower
  have ha : e.eps ≤ 1 - e.s^498 := by
    have := v.md_epsM.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) v.md_big)
    linarith only [this,v.md_s,v.md_pow (by decide : 1 ≤ 498),pow_one e.s]
  apply le_trans (pow_le_pow_of_le_one v.eps_pos.le v.md_eps1 (by decide : 11 ≤ (100:ℕ)))
  rw [show 11 = 1+(8+2) by decide,pow_add e.eps 1, pow_add e.eps 8,pow_one]
  exact mul_le_mul ha (mul_le_mul hf hp (pow_pos v.eps_pos _).le v.factor_pos.le)
    (by have := v.eps_pos; positivity) (v.eps_pos.le.trans ha)

end GoodCell
end OAI.NumberTheory.EllipticRank.Housing
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hop.Basic -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Wind Housing
open scoped Classical

namespace Stage
variable (t : Stage)

abbrev Haxis : Axis t.d := .inr 0

def prev : t.Row ≃ t.Row := Equiv.subRight 1

theorem offset_prev (i) : t.offset (t.prev i) = -t.offset i := by
  change t.offset (i-1) = _
  have odd : i.val % 2 ≠ (i-1).val % 2 := by
    have hn := NeZero.ne t.N
    by_cases h : i = 0
    · have ho : (1 : t.Row).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (by omega))
      rw [h,Fin.val_sub,ho,Fin.val_zero,Nat.mod_eq_of_lt (show 2*t.N-1+0 < _ by omega)]; omega
    rw [Fin.val_sub_one_of_ne_zero h]; have := Fin.val_ne_zero_iff.mpr h; omega
  unfold offset
  split <;> split <;> first | omega | rw [neg_neg] | rfl

theorem val_prev (i : t.Row) (h : i ≠ 0) : (t.prev i).val + 1 = i.val := by
  change (i-1).val + 1 = _
  rw [Fin.val_sub_one_of_ne_zero h]; have := Fin.val_ne_zero_iff.mpr h; omega

set_option maxRecDepth 4096 in
theorem offset_abs (i) : |t.offset i| = t.half := by
  unfold offset; split <;> simp [abs_of_pos t.half_range.1]

theorem offset_le (i) : |t.offset i| ≤ 1 := (t.offset_abs i).trans_le t.half_range.2

abbrev node (i : t.Row) (c : t.stock.C) := (t.stock.cell c).withH (t.offset i)

theorem goodNode (i c) : GoodCell t.toEnv (t.node i c) :=
  (t.fits.cells c).withH t.valid (t.offset_le i)

def hop (i : t.Row) (k : Axis t.d) := if k = t.Haxis then 2*t.offset i else 0

def cen (i : t.Row) (c : t.stock.C) := (t.node i c).center

def span (c : t.stock.C) := (t.stock.cell c).width t.toEnv 0

@[simp] theorem cen_H (i c) : t.cen i c t.Haxis = t.offset i := by
  simp [cen, node, Cell.center, Haxis]

@[simp] theorem span_tag (c k) : t.span c (.inr k) = t.eps := by simp [span,Cell.width]

@[simp] theorem span_H (c) : t.span c t.Haxis = t.eps := t.span_tag ..

theorem cen_off (i j c) {k} (h : k ≠ t.Haxis) : t.cen i c k = t.cen j c k := by
  cases k with
  | inl => rfl
  | inr a =>
    have : a ≠ 0 := fun e => h (by rw [e])
    simp [cen,node,Cell.center,this]

theorem cen_tag (i c a) : |t.cen i c (.inr a)| ≤ t.d :=
  (t.goodNode i c).tag_bdd _

theorem cen_prev (i c k) : t.cen i c k = t.cen (t.prev i) c k + t.hop i k := by
  unfold hop; split
  · subst k; rw [cen_H,cen_H,t.offset_prev]; ring
  · rw [add_zero]; exact t.cen_off _ _ _ (by assumption)

theorem cen_bdd (i c k) : |t.cen i c k| ≤ 2*t.M :=
  (t.goodNode i c).slope_all t.valid ((t.goodNode i c).center_mem t.valid) k

theorem span_bdd (c k) : t.eps ≤ t.span c k ∧ t.span c k ≤ 1 :=
  (t.fits.cells c).width_range t.valid k

theorem site_rect (i c) :
    (t.site i c : Set _) = rect (t.cen i c) (t.span c) :=
  (t.goodNode i c).sector t.valid

def trimSite (i : t.Row) (c : t.stock.C) :=
  cellSector t.toEnv ((t.node i c).core t.guard) t.guard

theorem trim_le (i c) : t.trimSite i c ≤ t.site i c :=
  ((t.goodNode i c).solid t.valid).core_le t.valid ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩
    ⟨t.valid.guard_pos.le,t.valid.guard_lt⟩

theorem trim_tag (i c p) (h : p ∈ (t.trimSite i c).cone) :
    CellCone t.toEnv (t.node i c) p t.guard := by
  have S := (t.goodNode i c).solid t.valid
  have hp := ((S.core t.valid.guard_lt).cone t.valid t.valid.guard_lt).mp h
  exact hp.of_core S t.valid t.valid.guard_pos.le le_rfl

theorem trim_rect (i c) :
    (t.trimSite i c : Set _) =
    rect (t.cen i c) (fun k => (1-t.guard)*t.span c k) := by
  unfold trimSite
  have s := ((t.goodNode i c).solid t.valid).core t.valid.guard_lt
  rw [s.sector t.valid t.valid.guard_lt]
  congr 1
  ext (_|a)
  · rfl
  · rw [span_tag]; rfl

theorem trim_mass (i c) :
    (1 - t.s^3) * (t.site i c).mass ≤ (t.trimSite i c).mass :=
  (t.goodNode i c).core_mass t.valid ⟨t.valid.guard_pos.le,le_rfl⟩ ⟨t.valid.guard_pos.le,le_rfl⟩

theorem v_pos : 0 < t.v := by exact pow_pos t.eps_pos _

set_option maxRecDepth 8192 in
def fuelSite (i : t.Row) : Sector (Axis t.d) :=
  .ofRect (fun k => t.hop i k / t.v)
    (fun _ => t.eps*t.margin / t.v)
    (fun _ => by exact div_pos (mul_pos t.eps_pos t.valid.margin_pos) t.v_pos)

theorem fuel_cone {q} {i} (h : q ∈ (t.fuelSite i).cone) :
    0 ≤ q none / t.v ∧
    ∀ k, |q (some k) - q none / t.v * t.hop i k| ≤ q none / t.v * t.eps * t.margin / 2 := by
  obtain ⟨h,g⟩ := (Sector.cone_rect (Sector.coe_ofRect ..)).mp h
  refine ⟨div_nonneg h t.v_pos.le, fun k => ?_⟩
  convert g k using 1
  · congr 2; ring
  · ring
end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hop.Mass -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Wind Housing MeasureTheory

namespace Stage
variable (t : Stage)

theorem site_lower (i c) : t.eps^100 ≤ (t.site i c).mass :=
  (t.goodNode i c).mass_lower t.valid t.M_eps

abbrev dens₀ := normalizer (dim (Axis t.d))

theorem site_upper (i c) : (t.site i c).mass ≤ t.dens₀ * t.eps^6 := by
  have h := (t.goodNode i c)
  let K := t.site i c
  refine (angular_upper K.compact.measurableSet K.compact.measure_lt_top.ne
    1 zero_lt_one (fun x _ => one_le_radius_dir _)).trans ?_
  rw [dens,one_pow,div_one]
  refine mul_le_mul_of_nonneg_left ?_ (normalizer_nonneg _)
  change _ ≤ t.eps ^ 6
  have s := h.solid t.valid
  unfold K site
  change volume.real (cellSector t.toEnv (t.node i c) : Set (Slope (Axis t.d))) ≤ _
  rw [s.volume t.valid zero_lt_one,sub_zero,one_mul]
  refine mul_le_of_le_one_left (pow_nonneg t.eps_pos.le _) ?_
  apply Finset.prod_le_one₀ (fun k _ => (s k).le)
  intro k _
  exact (h.width_range t.valid (.inl k)).2

private def rad := 1 / (t.eps*t.margin^2)

set_option maxRecDepth 8192 in
private theorem fuel_radius (i x) (hx : x ∈ t.fuelSite i) : radius (dir x) ≤ t.rad := by
  have h (k : Axis t.d) : |x k| ≤ t.rad*t.s := by
    have w : |x k - t.hop i k / t.v| ≤ t.eps*t.margin / t.v / 2 := hx k
    unfold hop at w
    have he := t.eps_pos
    have hs := t.s_pos
    have hv := t.v_pos
    have ha : |(if k = t.Haxis then 2*t.offset i else 0)| ≤ 2*t.half := by
      split
      · rw [abs_mul,t.offset_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      · rw [abs_zero]; exact mul_nonneg (by norm_num) t.half_range.1.le
    have qa := div_le_div_of_nonneg_right ha hv.le
    rw [show |(if k = t.Haxis then 2*t.offset i else 0)| / t.v = |(if k = t.Haxis then 2*t.offset i else 0) / t.v| by rw [abs_div,abs_of_pos hv]] at qa
    have h₁ : t.eps*t.margin ≤ t.half := by
      change _ ≤ t.eps / t.margin
      rw [le_div_iff₀ t.valid.margin_pos,mul_assoc,← sq]
      exact mul_le_of_le_one_right he.le (pow_le_one₀ t.valid.margin_pos.le (t.valid.md_pow_one 100))
    have h₂ : 3*t.half/t.v ≤ t.rad*t.s := by
      unfold Dial.half Dial.v rad Housing.Env.margin
      field_simp
      linarith only [t.valid.md_succ (by decide : 1<100) (by norm_num : (3:ℝ) ≤ 1000000),
        t.valid.md_succ (by decide : 0<99) (by norm_num : (3:ℝ) ≤ 1000000)]
    apply le_trans _ h₂
    rw [abs_le, mul_div_assoc]
    rw [mul_div_assoc] at qa
    constructor <;> linarith only [(abs_le.mp w).1,(abs_le.mp w).2,(abs_le.mp qa).1,
      (abs_le.mp qa).2,div_le_div_of_nonneg_right h₁ hv.le,div_pos t.half_range.1 hv]
  apply le_of_sq_le_sq _ (by unfold rad; exact (one_div_pos.mpr (mul_pos t.eps_pos (pow_pos t.valid.margin_pos 2))).le)
  rw [radius_sq]
  calc
    _ ≤ ∑ _ : Option (Axis t.d), (t.rad*t.s)^2 := by
      refine Finset.sum_le_sum ?_
      rintro (_|k) _
      · change 1^2 ≤ (_ : ℝ); apply pow_le_pow_left₀ zero_le_one
        unfold rad
        rw [one_div,le_inv_mul_iff₀ (mul_pos t.eps_pos (pow_pos t.valid.margin_pos 2)),mul_one]
        exact (mul_le_of_le_one_right t.eps_pos.le
          (pow_le_one₀ t.valid.margin_pos.le (t.valid.md_pow_one _))).trans t.ord_eps_s
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h k) _
    _ ≤ _ := by
      simp [Axis,Tag]
      have hs := t.s_pos
      have hd : ((t.d:ℝ)+7)*t.s^2 ≤ 1 := by
        have h := (mul_le_mul_of_nonneg_right
          (show (t.d:ℝ)+7 ≤ (t.d:ℝ)^2 by nlinarith only [t.d_large]) hs.le).trans t.valid.s_hi
        rw [sq,← mul_assoc]
        exact (mul_le_of_le_one_right (by positivity) t.valid.md_one).trans h
      linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg t.rad)]

set_option maxRecDepth 4096 in
theorem fuel_lower (i) : t.dens₀ * t.eps^4 ≤ (t.fuelSite i).mass := by
  let R := rad t
  have hr : 0 < R := by exact one_div_pos.mpr (mul_pos t.eps_pos (pow_pos t.valid.margin_pos _))
  refine le_trans ?_ (angular_lower (t.fuelSite i).compact.measurableSet R hr (fuel_radius t i))
  let w := t.eps*t.margin / t.v
  have hw : 0 < w := by exact div_pos (mul_pos t.eps_pos t.valid.margin_pos) t.v_pos
  unfold fuelSite
  change _ ≤ _ * volume.real (rect _ (fun _ => w))
  rw [volume_rect _ (fun _ => w) (fun _ => hw.le),Finset.prod_const]
  let n := Fintype.card (Axis t.d)
  have hn : n ≤ 100000*t.d := by
    simp [n,Tag]
    have hd : 1000000 ≤ t.d := by exact_mod_cast t.d_large
    omega
  have hM : 1 ≤ t.M := by exact t.valid.md_M1
  have hu : (R/w)^n ≤ t.eps⁻¹ := by
    refine (pow_le_pow_left₀ (by positivity) (show R/w ≤ t.M by
      have hs := t.s_pos
      have he := t.eps_pos
      apply le_trans _ t.valid.m_lo
      apply le_trans _ t.valid.md_z
      apply le_trans _ (pow_le_pow_right₀ t.valid.md_i (by decide : 300 ≤ (1000:ℕ)))
      unfold R w rad Dial.v Housing.Env.margin
      rw [inv_pow]
      apply le_of_eq
      field_simp) n).trans ((pow_le_pow_right₀ hM hn).trans t.M_eps)
  rw [div_pow] at hu
  rw [Finset.card_univ,dens,show dim (Axis t.d) + 1 = n + 2 by simp [dim,n],pow_add]
  change _ ≤ t.dens₀ / (R^n * R^2) * w^n
  have hR : t.eps^3 * R^2 ≤ 1 := by
    have he := t.eps_pos
    have hs := t.s_pos
    unfold R rad Housing.Env.margin
    field_simp
    exact t.eps_s.trans (t.valid.md_pow (by decide))
  have he := t.eps_pos
  have hd : 0 < t.dens₀ := normalizer_pos _
  have a := (div_le_iff₀ (pow_pos hw n)).mp hu
  have b : t.eps*R^n ≤ w^n := by
    rw [inv_mul_eq_div,le_div_iff₀ he] at a
    rwa [mul_comm]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (pow_pos hr n) (pow_pos hr 2))]
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul hR b (mul_pos he (pow_pos hr n)).le zero_le_one) hd.le]
end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Measure -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Housing Wind Gems
open scoped Classical

theorem Dial.klog (d : Dial) :
    d.k * Real.log 2 = d.width * d.n :=
  (div_mul_cancel₀ _ (by exact (lt_of_lt_of_le (by norm_num) d.n_large).ne')).symm

namespace Stage
variable (t : Stage)

theorem sizeRow : (Nat.card t.Row : ℝ) = 2*t.N := by simp [Row]
theorem sizeLab (r : Shard) :
    (Nat.card (t.RowLabel r) : ℝ) = Nat.card r.label * (2*t.N) := by
  rw [← t.sizeRow, Nat.card_prod, Nat.cast_mul]

theorem rows_mass (c : t.stock.C) :
    ∑ᶠ i, (t.site i c).mass = 2*t.N * t.ω c := by
  rw [ω,finsum_eq_sum_of_fintype,mul_div_cancel₀ _ (mul_pos (by norm_num : (0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large)).ne']

theorem ω_upper (c) : t.ω c ≤ t.dens₀ * t.eps^6 := by
  have h := FSum.upper _ (fun i => t.site_upper i c)
  rw [rows_mass,sizeRow] at h
  exact le_of_mul_le_mul_left h (mul_pos (by norm_num : (0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large))

theorem ω_lower (c) : t.eps^100 ≤ t.ω c := by
  have h := FSum.lower _ (fun i => t.site_lower i c)
  rw [rows_mass,sizeRow] at h
  exact le_of_mul_le_mul_left h (mul_pos (by norm_num : (0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large))

set_option maxRecDepth 4096 in
theorem site_two (i j c) : (t.site i c).mass ≤ 2*(t.site j c).mass := by
  let a := t.toEnv.factor * (t.stock.cell c).payload
  have h (k) : |(t.site k c).mass - a| ≤ t.s^490*a := (t.goodNode k c).mass t.valid
  have small : t.s^490 ≤ 1/10 := by exact (pow_le_of_le_one t.s_pos.le t.valid.md_one (by decide)).trans (t.s_small.trans (by norm_num))
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h i)) (pow_pos t.s_pos 490)
  linarith only [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1,mul_le_mul_of_nonneg_right small ha,ha]

theorem site_le (i c) : (t.site i c).mass ≤ 2*t.ω c := by
  have h := FSum.lower _ (fun j => t.site_two i j c)
  rw [← mul_finsum,rows_mass,sizeRow,mul_left_comm 2 _ (t.ω c)] at h
  exact le_of_mul_le_mul_left h (mul_pos (by norm_num : (0:ℝ)<2) (lt_of_lt_of_le (by norm_num) t.N_large))

theorem W_upper : t.W ≤ t.dens₀ * t.eps^5 := by
  unfold W
  refine (div_le_self (finsum_nonneg fun _ => (t.ω_pos _).le) t.ratio_ge).trans ?_
  refine (FSum.upper _ (fun _ => t.ω_upper _)).trans ?_
  rw [Nat.card_prod]
  push_cast
  have he := t.eps_pos
  have hd : 0 < t.dens₀ := normalizer_pos _
  have hm : (Nat.card t.stock.slot:ℝ)*(Nat.card t.D:ℝ) ≤ t.eps⁻¹ := by
    apply le_trans _ t.valid.md_eps
    apply le_trans _ (pow_le_pow_right₀ t.valid.md_M1 (by decide : 2 ≤ (10:ℕ)))
    rw [sq]
    exact mul_le_mul t.fits.count_slot (t.card.trans ((le_self_pow₀ t.valid.md_i (by decide)).trans
      (t.valid.md_z.trans t.z_M))) (Nat.cast_nonneg _) t.valid.M_pos.le
  apply (mul_le_mul_of_nonneg_right hm (mul_pos hd (pow_pos he 6)).le).trans_eq
  field_simp

theorem W_fuel (i) : t.W ≤ t.eps * (t.fuelSite i).mass := by
  exact t.W_upper.trans ((show t.dens₀ * t.eps^5 = t.eps*(t.dens₀*t.eps^4) by ring).trans_le
    (mul_le_mul_of_nonneg_left (t.fuel_lower i) t.eps_pos.le))

theorem W_le : t.W ≤ t.eps := by
  refine (t.W_fuel 0).trans (mul_le_of_le_one_right t.eps_pos.le (Sector.mass_le _))

theorem W_lower : t.eps^101 ≤ t.W := by
  unfold W
  rw [le_div_iff₀ t.ratio_pos]
  refine le_trans ?_ (FSum.lower _ (fun _ => t.ω_lower _))
  have hi : (t.I.G:ℝ) ≤ t.N :=
    (le_self_pow₀ t.I.G_one (by decide : (10000:ℕ) ≠ 0)).trans t.G_N
  have ha : (t.N:ℝ) ≤ t.eps⁻¹ :=
    (le_self_pow₀ (le_trans (by norm_num) t.N_large) (by decide : (10000:ℕ) ≠ 0)).trans
      (t.N_n.trans (t.n_H.trans (((le_self_pow₀ (le_trans (by norm_num) t.H_large)
        (by decide : (10000:ℕ) ≠ 0)).trans t.H_s).trans (inv_anti₀ t.eps_pos t.ord_eps_s))))
  apply (mul_le_mul_of_nonneg_left (t.ratio_le.trans (hi.trans ha)) (pow_pos t.eps_pos _).le).trans
  rw [pow_succ, mul_assoc,mul_inv_cancel₀ t.eps_pos.ne',mul_one]
  exact le_mul_of_one_le_left (pow_pos t.eps_pos _).le (by exact_mod_cast Nat.card_pos)

theorem labs_mass (r : Shard) (c) :
    (∑ᶠ i : t.RowLabel r, (t.site i.2 c).mass) =
      Nat.card (t.RowLabel r) * t.ω c := by
  rw [FSum.prod]
  simp only [rows_mass, FSum.const,sizeLab,mul_assoc]

variable {r : Shard} (a : Shape (t.g r))

def mu := ∑ᶠ z : a.slot, t.ω (a.cell z)

theorem mu_eq : t.mu a = a.vol * t.W / t.width := by
  rw [eq_div_iff t.width_pos.ne',mu,finsum_mul, Shape.vol,finsum_mul]
  exact finsum_congr fun _ => (div_mul_cancel₀ _ t.W_pos.ne').symm

theorem mu_nn : 0 ≤ t.mu a := finsum_nonneg fun _ => (t.ω_pos _).le

theorem mass_single (i) :
    ∑ᶠ z : a.slot, (t.site i (a.cell z)).mass ≤ 2*t.mu a := by
  rw [mu,mul_finsum]
  exact FSum.le fun z => t.site_le _ _

abbrev Wire := t.RowLabel r × a.slot

abbrev air (x : t.Wire a) := t.site x.1.2 (a.cell x.2)
abbrev focus (x : t.Wire a) := t.trimSite x.1.2 (a.cell x.2)

def see : a.Label ≃+ (t.Wire a → t.R) where
  toFun v x := a.coord (v x.1) x.2
  invFun f i := a.coord.symm (fun z => f (i,z))
  left_inv v := by ext; simp
  right_inv f := by ext; simp
  map_add' v w := by ext; simp

theorem mass_total :
    ∑ᶠ x, (t.air a x).mass = Nat.card (t.RowLabel r) * t.mu a := by
  rw [FSum.prod,FSum.comm,mu,mul_finsum]
  exact finsum_congr fun z => t.labs_mass r (a.cell z)

theorem mass_vol :
    (∑ᶠ x, (t.air a x).mass) * (t.k * Real.log 2) = t.E r * a.vol := by
  rw [t.mass_total,t.klog,E,t.mu_eq]
  field_simp [t.width_pos.ne']

theorem log_ring : Real.log (Nat.card t.R) = t.k * Real.log 2 := by
  simp [R,Nat.card_eq_fintype_card,ZMod.card,Real.log_pow]

def cap (r : Shard) (K : Sector (Axis t.d)) :=
  K.mass * Real.log (Nat.card t.R) / t.E r

theorem caps :
    ∑ᶠ x, t.cap r (t.air a x) = a.vol := by
  unfold cap
  rw [FSum.div,← finsum_mul,t.log_ring,t.mass_vol,
    mul_div_cancel_left₀ _ (t.E_pos r).ne']

theorem cap_row (i) :
    ∑ᶠ x : t.Wire a, (if x.1.2 = i then t.cap r (t.air a x) else 0)
    ≤ a.vol / t.N := by
  let row j := ∑ᶠ z, t.cap r (t.site j (a.cell z))
  have h (l : t.RowLabel r) :
      (∑ᶠ z, if l.2 = i then t.cap r (t.air a (l,z)) else 0) =
      if l.2 = i then row l.2 else 0 := by
    split
    · subst i; simp [air,row]
    · simp [*]
  rw [FSum.prod,finsum_congr h,FSum.prod]
  change (∑ᶠ _ : r.label, ∑ᶠ j, if j = i then row j else 0) ≤ _
  rw [FSum.const,finsum_eq_sum_of_fintype]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold row cap
  rw [FSum.div, ← finsum_mul,t.log_ring,t.klog]
  calc
    _ ≤ Nat.card r.label * ((2*t.mu a)*(t.width*t.n) / t.E r) := by
      have := t.width_pos; have := t.E_pos r
      gcongr
      exact t.mass_single ..
    _ = _ := by
      have hn : (Nat.card r.label : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
      rw [t.mu_eq,E,t.sizeLab]
      field_simp [hn,t.n_pos.ne',t.width_pos.ne',t.W_pos.ne']
end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Move.Tune -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

variable (t : Theater) {r : Shard} (a : Shape (t.g r))

abbrev ear (x : t.Wire a) (f : t.Ω r → a.Label) : t.Ω r → t.R :=
  fun u => t.see a (f u) x

def Tune (f : t.Ω r → a.Label) : Prop :=
  ∀ x, Typed (t.air a x) (t.ear a x f)

variable {t a} {f g : t.Ω r → a.Label} {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}

lemma live_ear (l : τ.Live G f) (x) : τ.Live G (t.ear a x f) :=
  l.map (fun y => t.see a y x)

lemma ear_live (l : ∀ x, τ.Live G (t.ear a x f)) : τ.Live G f :=
  (Live.pi (f := t.see a ∘ f) l).of (fun _ _ h => (t.see a).injective h)

lemma held_ear {R : Realm (t.space r)} {p} (h : R.Holds f p) (x) :
    R.Holds (t.ear a x f) p :=
  h.map (fun y => t.see a y x)

lemma ear_held {R : Realm (t.space r)} {p} (h : ∀ x, R.Holds (t.ear a x f) p) :
    R.Holds f p :=
  R.read _ h (fun _ _ e => (t.see a).injective (funext e))

lemma ear_add (x) : t.ear a x (f+g) = t.ear a x f + t.ear a x g := by
  funext; simp [ear]
lemma ear_neg (x) : t.ear a x (-f) = -t.ear a x f := by
  funext; simp [ear]
lemma ear_sub (x) : t.ear a x (f-g) = t.ear a x f - t.ear a x g := by
  funext; simp [ear]
lemma ear_zero (x) : t.ear a x 0 = 0 := by
  funext; simp [ear]

lemma ear_agree (h : ∀ x, Agree (t.ear a x f) (t.ear a x g)) : Agree f g := by
  intro R p
  refine ear_held fun x => ?_
  rw [ear_sub]
  exact h x R p

lemma agree_ear (h : Agree f g) (x) : Agree (t.ear a x f) (t.ear a x g) := by
  intro R p
  rw [← ear_sub]
  exact held_ear (h R p) _

variable {b : Shape (t.g r)}

lemma ear_map (e : a.Hom b) (x : t.Wire b) :
    t.ear b x (fun u j => e (f u j)) =
      ∑ᶠ z : Fiber a (b.cell x.2), fun u => cf e x.2 z * t.ear a (x.1,z) f u := by
  funext u
  let := Fintype.ofFinite (Fiber a (b.cell x.2))
  simp_rw [finsum_eq_sum_of_fintype,Finset.sum_apply,← finsum_eq_sum_of_fintype]
  exact cf_fiber e _ _

lemma cheap_register (h : ∀ x, Cheap (t.ear a x f) (t.cap r (t.air a x))) : Cheap f a.vol := by
  rw [← t.caps a]
  exact Cheap.reflect (t.see a).injective (.pi h)

lemma cheap_cap {k : Sector (Housing.Axis t.d)} {x : t.Ω r → t.R} (h : Typed k x) :
    Cheap x (t.cap r k) := by
  have i := Cheap.typed h
  rwa [t.DZ, ← div_eq_mul_inv] at i

namespace Tune

lemma add (h : t.Tune a f) (j : t.Tune a g) : t.Tune a (f+g) := by
  intro x; rw [ear_add]; exact (h x).add (j x)
lemma neg (h : t.Tune a f) : t.Tune a (-f) := by
  intro x; rw [ear_neg]; exact (h x).neg
lemma sub (h : t.Tune a f) (j : t.Tune a g) : t.Tune a (f-g) := by
  intro x; rw [ear_sub]; exact (h x).sub (j x)
lemma zero : t.Tune a 0 := by intro x; rw [ear_zero]; exact .zero

lemma color (h : t.Tune a f) (x) : Colorful (t.ear a x f) := (h x).color

lemma cheap (h : t.Tune a f) : Cheap f a.vol :=
  cheap_register (fun x => cheap_cap (h x))

lemma map (h : t.Tune a f) (e : a.Hom b) : t.Tune b (fun u j => e (f u j)) := by
  intro x
  rw [ear_map]
  refine typed_fin fun z => ?_
  have m : t.air a (x.1,z) = t.air b x := congrArg (t.site x.1.2) z.2
  rw [← m]
  exact (h _).map (cf e x.2 z * ·)

lemma pi {I : Type} [Finite I] {a : I → Shape (t.g r)} {f : ∀ i, t.Ω r → (a i).Label}
    (h : ∀ i, t.Tune (a i) (f i)) :
    t.Tune (.pi a) (fun u j i => f i u j) :=
  fun x => h x.2.1 (x.1,x.2.2)

lemma prod {g : t.Ω r → b.Label} (h : t.Tune a f) (i : t.Tune b g) :
    t.Tune (a.prod b) (fun u j => (f u j, g u j)) := by
  rintro ⟨w,x|y⟩
  · exact h (w,x)
  · exact i (w,y)

lemma perm (h : t.Tune a f) (π : (t.lab r).Perm) :
    t.Tune a (f ∘ π.act) := fun x => (h x).perm π
end Tune
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Move.Virgin -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {A B : Type}

abbrev recode (e : A ≃ B) (x : Station E.C B) : Station E.C A :=
  ((Reel.rename_iso _ e (.refl _)).ready x.ready).box

lemma OpenAir.recode (e : A ≃ B) {x : Station E.C B} {c : ℝ}
    (h : OpenAir E x c) : OpenAir E (Gate.recode e x) c where
  rate := by
    rw [← h.rate]
    exact congrArg (· * _) ((Reel.rename_iso ..).e x.ready.roll)
  height :=
    ((Gate.recode e x).ready.ht_iso x.ready (Reel.rename_iso ..)).trans h.height

lemma hue_recode {x : Station E.C B} {k : Sector ι} {D : Type} (e : A ≃ B)
    (f : B → D) (h : Hue E.a x k f) :
    Hue E.a (recode e x) k (f ∘ e) :=
  (hue_iso E.a (recode e x) x (Reel.rename_iso ..) f).mpr h

namespace Theater
open Gems
variable (t : Theater) {r : Shard} (a : Shape (t.g r))

def spring : Station t.C a.Label :=
  recode (E := t.space r) (t.see a).toEquiv (piAir (F := t.space r)
    (fun x => sectorStation t.C t.frame (t.air a x) t.R))

lemma spring_open : OpenAir (t.space r) (t.spring a) a.vol := by
  rw [← t.caps a]
  unfold spring
  refine .recode _ (.pi fun _ => ?_)
  rw [Stage.cap, div_eq_mul_inv, ← t.DZ]
  exact .sector ..

lemma spring_hue (x) :
    Hue t.frame (t.spring a) (t.air a x) (fun f => t.see a f x) := by
  unfold spring
  refine hue_recode (E := t.space r) (t.see a).toEquiv (fun f => f x) ?_
  exact hueAir x id (fresh_hue _ _ _ _)

lemma spring_tune (w : (t.lab r).Seat (t.spring a)) :
    t.Tune a w.sym :=
  fun x => Hue.seat (E := t.space r) w (t.spring_hue a x)
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Song.Track -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

structure Frame (t : Theater) (r : Shard) where
  τ : (t.lab r).Trace
  deck : Exact (t.Ω r)
  good : τ.Good deck

local instance stringMod {t : Stage} {r : Shard} (a : Shape (t.g r)) :
    Module (t.g r).𝕜 a.Sig := a.mod

namespace Frame
variable {t : Theater} {r : Shard} (F : t.Frame r)

def strings (a : Shape (t.g r)) : AddSubgroup (t.Ω r → a.Label) :=
  { add_mem' h g := ⟨h.1.add g.1,h.2.map₂ g.2 (·+·)⟩
    carrier := {f | t.Tune a f ∧ F.τ.Live F.deck f}
    neg_mem' h := ⟨h.1.neg,h.2.map (- ·)⟩
    zero_mem' := ⟨.zero,live_zero⟩ }

def Track (a : Shape (t.g r)) := ↥(F.strings a)

variable {F} {a b c : Shape (t.g r)}

instance : AddCommGroup (F.Track a) := by unfold Track; infer_instance

namespace Track

abbrev sig (x : F.Track a) := (Subtype.val x : t.Ω r → a.Label)

lemma tune (x : F.Track a) : t.Tune a x.sig := x.2.1
lemma live (x : F.Track a) : F.τ.Live F.deck x.sig := x.2.2

abbrev H (x : F.Track a) := F.τ.H F.deck x.sig

lemma cap (x : F.Track a) : x.H ≤ a.vol := x.tune.cheap.H F.good x.live

lemma mono {x : F.Track a} {y : F.Track b} (h : ∀ u v, y.sig u = y.sig v → x.sig u = x.sig v) :
    x.H ≤ y.H := F.good.H_mono y.live h

lemma pair_bound {x : F.Track a} {y : F.Track b} {z : F.Track c}
    (h : ∀ u v, x.sig u = x.sig v → y.sig u = y.sig v → z.sig u = z.sig v) :
    z.H ≤ x.H + y.H :=
  (F.good.H_mono (x.live.pair y.live) fun u v e =>
    h u v (Prod.mk.inj e).1 (Prod.mk.inj e).2).trans
    (F.good.H_pair x.live y.live)

lemma triangle (x y : F.Track a) : (x+y).H ≤ x.H + y.H :=
  pair_bound (fun _ _ => congrArg₂ (·+·))

lemma triangle_sub (x y : F.Track a) : (x-y).H ≤ x.H + y.H :=
  pair_bound (fun _ _ => congrArg₂ (·-·))

lemma compare (x y : F.Track a) : x.H ≤ y.H + (x-y).H := by
  simpa using triangle y (x-y)

lemma change_le {x y : F.Track a} (h : Agree x.sig y.sig) : x.H ≤ y.H := by
  simpa using F.good.H_compare x.live y.live ((agreed_at h.symm 1 F.τ).up Test.snd_le)

lemma change {x y : F.Track a} (h : Agree x.sig y.sig) : x.H = y.H :=
  (change_le h).antisymm (change_le h.symm)

lemma zero : (0 : F.Track a).H = 0 :=
  F.good.H_zero fun _ _ => rfl

lemma dist_symm (x y : F.Track a) : (x-y).H ≤ (y-x).H := by
  rw [← neg_sub y x]
  exact mono fun _ _ => congrArg (- ·)

lemma dist_triangle (x y z : F.Track a) : (x-z).H ≤ (x-y).H + (y-z).H := by
  simpa using triangle (x-y) (y-z)

lemma ext {x y : F.Track a} (h : ∀ u i, x.sig u i = y.sig u i) : x = y :=
  Subtype.ext (funext fun u => funext (h u))

def map (x : F.Track a) (e : a.Hom b) : F.Track b :=
  ⟨_,x.tune.map e, x.live.map (fun (z : a.Label) i => e (z i))⟩

lemma map_cap (x : F.Track a) (e : a.Hom b) : (x.map e).H ≤ x.H :=
  mono fun _ _ => congrArg (fun (z : a.Label) i => e (z i))

@[simp] lemma map_zero (x : F.Track a) : x.map (0 : a.Hom b) = 0 := rfl

@[simp] lemma map_id (x : F.Track a) : x.map LinearMap.id = x := rfl

@[simp] lemma map_neg (x : F.Track a) (e : a.Hom b) : x.map (-e) = -x.map e := rfl

lemma map_comp (x : F.Track a) (e : a.Hom b) (f : b.Hom c) :
    x.map (f.comp e) = (x.map e).map f := rfl

lemma add_map (x y : F.Track a) (e : a.Hom b) : (x+y).map e = x.map e + y.map e :=
  ext fun _ _ => map_add e _ _

lemma sub_map (x y : F.Track a) (e : a.Hom b) : (x-y).map e = x.map e - y.map e :=
  ext fun _ _ => map_sub e _ _

def pair (x : F.Track a) (y : F.Track b) : F.Track (a.prod b) :=
  ⟨_,x.tune.prod y.tune,x.live.map₂ y.live (fun (p : a.Label) (q : b.Label) i => (p i,q i))⟩

abbrev fst (x : F.Track (a.prod b)) := x.map (b := a) (LinearMap.fst _ _ _)
abbrev snd (x : F.Track (a.prod b)) := x.map (b := b) (LinearMap.snd _ _ _)

lemma pair_cap (x : F.Track a) (y : F.Track b) : (x.pair y).H ≤ x.H + y.H :=
  pair_bound (fun _ _ => congrArg₂ (fun (p : a.Label) (q : b.Label) i => (p i,q i)))

def Listen (x : F.Track a) (cost : ℝ) (s : F.Track b) : Prop :=
  F.τ.May (tap x.sig 1) (F.deck.stamp 0 + tap s.sig 1) cost

namespace Listen
variable {s : F.Track b} {x : F.Track a} {y : F.Track c} {d e : ℝ}

lemma entropy (h : x.Listen d s) : x.H ≤ s.H + d :=
  F.good.H_compare x.live s.live h

lemma self : x.Listen 0 x := .le Test.snd_le

lemma mono (h : x.Listen d s) (m : d ≤ e) : x.Listen e s := May.mono h m

lemma chain (h : x.Listen d s) (j : y.Listen e x) : y.Listen (d+e) s := by
  unfold Listen
  exact May.bind h (May.up j (add_le_add Test.fst_le le_rfl))

lemma by_eq (h : x.Listen d s) (e : ∀ u v, x.sig u = x.sig v → y.sig u = y.sig v) :
    y.Listen d s :=
  May.down h (Test.exact_le.mpr fun _ _ t => e _ _ (t.eq le_rfl))

lemma map (h : x.Listen d s) (e : a.Hom c) : (x.map e).Listen d s :=
  h.by_eq fun _ _ => congrArg (fun (z : a.Label) i => e (z i))

lemma fst {x : F.Track (a.prod c)} (h : x.Listen d s) : x.fst.Listen d s := h.map _
lemma snd {x : F.Track (a.prod c)} (h : x.Listen d s) : x.snd.Listen d s := h.map _

lemma pair (h : x.Listen d s) (j : y.Listen e s) :
    (x.pair y).Listen (d+e) s :=
  (May.add h j).down (Test.exact_le.mpr fun _ _ k =>
    congrArg₂ (fun (p : a.Label) (q : c.Label) i => (p i,q i))
      (k.eq Test.fst_le) (k.eq Test.snd_le))

lemma add {y : F.Track a} (h : x.Listen d s) (j : y.Listen e s) :
    (x+y).Listen (d+e) s :=
  (May.add h j).down (Test.exact_le.mpr fun _ _ k =>
    congrArg₂ (·+·) (k.eq Test.fst_le) (k.eq Test.snd_le))

lemma change {y : F.Track a} (h : x.Listen d s) (j : Agree x.sig y.sig) :
    y.Listen d s := by simpa [Listen] using (agreed_at j 1 F.τ).trans h
end Listen
end Track
end Frame
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Bridge.Link -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

variable {A : Type}

abbrev Player (r : Shard) (p : t.Packet A) :=
  (t.lab r).Seat (Kit.st p.desk.2)

lemma packet_rate (r : Shard) (p : t.Packet A) :
    (t.lab r).rate (Kit.st p.desk.2) = t.Pe r p := by
  rw [Env.rate,← Kit.e_eq,t.DZ]
  exact (div_eq_mul_inv ..).symm

lemma packet_ht (r : Shard) (p : t.Packet A) :
    (t.lab r).ht (Kit.st p.desk.2) = t.Ph r p := by
  rw [Env.ht,← Kit.ht_eq]

lemma Display.price {s} {f : t.Ω r → A} {x : Flow.Deck t.P.flow A}
    (h : Display s f x) : H₀ s f = x.ent / t.E r := by
  rw [h.H,t.DZ,div_eq_mul_inv]

namespace Player
variable {p : t.Packet A} (w : Player r p)

abbrev note := p.signal ∘ w.sym

lemma display : Display {w.root} w.note p.deck :=
  Display.packet ..

lemma L : L₀ {w.root} w.note := w.display.live

lemma H : H₀ {w.root} w.note = t.Pe r p := by
  rw [w.display.price,Flow.Packet.ent_deck]

lemma height : w.root.ht = t.Ph r p := w.ht.trans (packet_ht ..)

lemma from_sym (d) : tap w.note d ≤ tap w.sym d :=
  Test.exact_le.mpr fun _ _ e => congrArg p.signal (e.eq le_rfl)

lemma to_sym (d) : tap w.sym d ≤ tap w.note d :=
  Test.exact_le.mpr fun _ _ e => p.inj (e.eq le_rfl)

lemma tune {p : t.Reg r a} (w : Player r p)
    (h : t.Tone r a p) : t.Tune a w.note :=
  fun x => Hue.seat (E := t.space r) w (h x.1 x.2)

end Player

abbrev Theater.clean (t : Theater) (r : Shard) (s : Finset (t.lab r).Root) : t.Frame r :=
  ⟨_,_,good_roots s 0⟩

abbrev Pile.Seat (x : Pile t r a) := Player r x.packet

namespace Pile.Seat
variable {x : Pile t r a} (w : x.Seat)

lemma tuned : t.Tune a w.note := w.tune x.tone

lemma on {s} (m : w.root ∈ s) : L₀ s w.note :=
  L₀_sub (Finset.singleton_subset_iff.mpr m) w.L

abbrev sing {s} (m : w.root ∈ s) : (t.clean r s).Track a :=
  ⟨w.note,w.tuned,w.on m⟩

lemma steady {s} (m : w.root ∈ s) : (w.sing m).H = x.e :=
  (H₀_subset (Finset.singleton_subset_iff.mpr m) w.L).trans w.H

lemma fresh (x : Pile t r a) (s : Finset (t.lab r).Root) :
    ∃ w : x.Seat, w.root ∉ s := LEX.Env.Seat.exists_fresh _ _

end Pile.Seat

lemma Pile.cap (x : Pile t r a) : x.e ≤ a.vol := by
  let w : x.Seat := ⟨0⟩
  rw [← w.steady (Finset.mem_singleton_self _)]
  exact Track.cap _

namespace Theater
variable (t : Theater) {r : Shard} (a : Shape (t.g r))

def fountain : Pile t r a where
  packet := ⟨(t.lab r).bundle (t.spring a),id,fun _ _ => id⟩
  tone i z := t.spring_hue a (i,z)

lemma fountain_e : (t.fountain a).e = a.vol :=
  (packet_rate r _).symm.trans (t.spring_open a).rate

lemma fountain_ht : (t.fountain a).ht = 0 := by
  apply (packet_ht r _).symm.trans
  change (t.lab r).ht (t.spring a) = _
  rw [Env.ht,(t.spring_open a).height,zero_div]
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Stock -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Theater

variable (t r)

abbrev sourcePile := t.fountain (t.S r)

def twin : Pile t r (t.Pair r) where
  packet := (t.sourcePile r).packet.map (fun x i => (x i,x i))
    (fun _ _ h => funext fun i => congrArg Prod.fst (congrFun h i))
  tone := by
    rintro i (z|z) <;> exact (t.sourcePile r).tone i z

lemma twin_e : (t.twin r).e = (t.S r).vol := t.fountain_e (t.S r)
lemma twin_cost : (t.twin r).ht = 0 := t.fountain_ht (t.S r)
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cash.Company -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Spectrum Gems OAI.NumberTheory.EllipticRank.Inv

namespace Script
variable {t : Script} {r s : Shard}

namespace Play
variable (q : Play t r)
open Mark Key

abbrev supplier : Supplier t.toTheater r (t.cat r)
  | .mark (.gate _) => t.twin r
  | .mark (.mask u) => q.m.supply u
  | .win j => q.win j
  | .nil _ => Pile.nil ..

abbrev cast : Cast t r where
  packet
    | .key k => (q.supplier k).packet
    | .aux a => (t.side r).packet a
  score j := (q.m.bill j).receipt.award

lemma match_bill (j) : q.supplier.bill (q.cast.award j) = q.m.bill j := rfl

lemma honors {d} (h : q.cast.Accept d) : q.supplier.honors d := by
  cases h with
  | award j =>
    constructor
    · exact q.m.scope j
    · exact le_rfl
  | pad a ha =>
    refine ⟨⟨ha,?_,fun _ => ha, nofun, nofun⟩,
      q.supplier.pad_award _ _⟩
    change (Fintype.card Empty : ℝ) ≤ _
    simp

lemma win_near (j) : (q.supplier.invoice (q.cast.award j)).Near (q.win j) := q.near j

variable (C : t.Rolling)
include C

lemma mask_loss (u) : (q.m.set u).loss ≤ (t.N:ℝ)⁻¹ :=
  (q.m.set u).bound (q.m.best u) C (q.m.home u)

lemma mask_cost (u) : (q.m.set u).x.ht ≤ (t.item u).h + (t.N:ℝ)⁻¹ :=
  sub_le_iff_le_add'.mp ((q.m.set u).pays.2.2.1.trans (q.mask_loss C u))

lemma quality : q.cast.Quality where
  tone k := (q.supplier k).tone
  side _ := rfl
  fresh_rate := q.m.rate
  fresh_cost := q.m.cost
  gate_rate _ := t.twin_e r
  gate_cost _ := (t.twin_cost r)
  mask u := (q.m.set u).tuned
  mask_rate u :=
    sub_le_iff_le_add'.mp ((q.m.set u).pays.2.2.2.trans (q.mask_loss C u))
  mask_cost := q.mask_cost C

lemma supply_rate (k) : (q.supplier k).e ≤ (t.I.M:ℝ)^4 := by
  apply (C.cap _).trans
  apply le_trans (b := (t.I.M:ℝ)) _ (by exact le_self_pow₀ t.I.M_one (by decide))
  cases k with
  | mark m =>
    exact (t.vol_pair r).trans (by exact (pow_le_pow_right₀ t.I.G_one (by decide : 3 ≤ (64:ℕ))).trans t.I.G_le)
  | win j => exact (t.demand j).src_le
  | nil a => exact a.property

lemma supply_cost : ∀ k, (q.supplier k).ht ≤ (t.I.M:ℝ)^4
  | .mark (.mask none) => q.m.cost.le.trans (by positivity)
  | .mark (.mask (some u)) => (q.mask_cost C u).trans
      ((add_le_add_left (t.item u).h_le _).trans (by
        have a := (pow_le_pow_right₀ t.I.G_one (by decide : 4 ≤ (64:ℕ))).trans t.I.G_le
        have b := inv_le_one_of_one_le₀ (le_trans (by norm_num) t.N_large)
        linarith only [a,b,t.I.M_one,t.I.mul_small_pow (by decide : 1 < 4) (by norm_num : (2:ℝ) ≤ 1000000)]))
  | .mark (.gate _) => (t.twin_cost r).le.trans (by positivity)
  | .win j => (q.m.scope j).winner_cost C _ (q.near j)
  | .nil _ => (Pile.nil_ht ..).le.trans (by positivity)

lemma meets : q.cast.Meets where
  rate_nn s := div_nonneg (q.cast.packet s).desk.2.e_nonneg (t.E_pos r).le
  cost_nn s := div_nonneg (q.cast.packet s).desk.2.ht_nonneg (t.Z_pos r).le
  rate_le
    | .key k => q.supply_rate C k
    | .aux a => (t.side r).rate_le a
  cost_le
    | .key k => q.supply_cost C k
    | .aux a => (t.side r).cost_le a
  nil _ := ⟨Pile.nil_e ..,Pile.nil_ht ..⟩
  score_le j := ((q.m.scope j).price_bound C).trans (by exact t.I.small_pow (by decide))
end Play
end Script
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Line -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Stage
variable (t : Stage)

abbrev Page (r) := t.RowLabel r × t.stock.slot

abbrev block (i : t.RowLabel r) (l : t.stock.slot) :
    (t.Pair r).Label →+ (t.Lane → t.R) where
  toFun x a := t.pitch r (a := t.Pair r) i (t.line r l a) x
  map_zero' := by funext a; cases a <;> rfl
  map_add' _ _ := by funext a; cases a <;> rfl

abbrev pages (r) : (t.Pair r).Label ≃ (t.Page r → t.Lane → t.R) where
  toFun x p := t.block p.1 p.2 x
  invFun f i := (fun z => ⟨f (i,z.1) (.inl z.2)⟩,fun z => ⟨f (i,z.1) (.inr z.2)⟩)
  left_inv _ := rfl
  right_inv _ := by funext _ a; cases a <;> rfl

lemma line_cell (l a) : (t.Pair r).cell (t.line r l a) = t.stock.color l :=
  by cases a <;> rfl

lemma line_cover (z : (t.Pair r).slot) : ∃ l a, t.line r l a = z := by
  rcases z with (⟨l,a⟩|⟨l,a⟩)
  · exact ⟨l,.inl a,rfl⟩
  · exact ⟨l,.inr a,rfl⟩

abbrev area (i : t.RowLabel r) (l : t.stock.slot) := t.site i.2 (t.stock.color l)

end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Tag.Print -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard}

open OAI.NumberTheory.RankCircuits.Spectrum

namespace Theater

def mist (t : Theater) (r) := t.eps^100000*((t.space r).D/(t.space r).Z)
 
def fog (t : Theater) (r) := t.eps^10000*((t.space r).D/(t.space r).Z)

lemma mist_nn (t : Theater) (r) : 0 ≤ t.mist r := by
  unfold mist; rw [t.DZ]; have := t.E_pos r; positivity

set_option maxRecDepth 8192 in
lemma mist_le (t : Theater) (r) : t.mist r ≤ t.fog r := by
  unfold mist fog
  rw [t.DZ]
  have he : t.eps ≤ 1 :=
    t.eps_s.trans (pow_le_one₀ t.s_pos.le (t.s_small.trans (by norm_num)))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one t.eps_pos.le he (by decide : (10000 : ℕ) ≤ 100000))
    (inv_nonneg.mpr (t.E_pos _).le)

set_option maxRecDepth 16384 in
lemma page_fee {s} {k : ℝ} (small : k ≤ 2) (eq : t.E s = k*t.E r) :
    Nat.card (t.Page s) * t.fog r ≤ t.eps^16 := by
  rw [fog,t.DZ,Nat.card_prod]
  push_cast
  have he := t.eps_pos
  have hE := t.E_pos r
  have hs := eq.trans_le (mul_le_mul_of_nonneg_right small hE.le)
  have hm : t.M ≤ t.eps⁻¹ := (le_self_pow₀ t.valid.md_M1 (by decide : (10:ℕ) ≠ 0)).trans t.valid.md_eps
  have a : (Nat.card (t.RowLabel s):ℝ)*t.eps^101 ≤ 2*t.E r := by
    apply le_trans _ hs
    unfold Stage.E
    exact mul_le_mul (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_trans (by norm_num) t.n_large))
      t.W_lower (pow_pos he _).le (by positivity)
  have b : (Nat.card t.stock.slot:ℝ)*t.eps ≤ 1 :=
    (mul_le_mul_of_nonneg_right (t.fits.count_slot.trans hm) he.le).trans_eq (inv_mul_cancel₀ he.ne')
  have c := mul_le_mul a b (by positivity) (by positivity)
  rw [← mul_assoc,← div_eq_mul_inv, div_le_iff₀ hE]
  have d : 2*t.eps^9898 ≤ t.eps^16 := by
    have p := pow_le_pow_of_le_one he.le t.valid.md_eps1 (by decide : 17 ≤ (9898:ℕ))
    linarith only [p,mul_le_mul_of_nonneg_right t.ord_eps_one (pow_pos he 16).le]
  linarith only [mul_le_mul_of_nonneg_right c (pow_nonneg he.le 9898),
    mul_le_mul_of_nonneg_right d hE.le]

namespace Item

def Marked (A : t.Item) (w m : t.Row → ℝ) (p : Pile t r (t.Pair r)) :=
  ∀ (i : t.RowLabel r) l, Costume t.frame (t.area i l) A.sku (w i.2) (m i.2) p.packet.desk.2
    (t.lineLift r i l ∘ p.packet.signal)

variable {s : Shard} (A : t.Item) (F : t.Frame r)

def Manuscript (w m : t.Row → ℝ) (x : t.Ω r → (t.Pair s).Label) :=
  ∀ (i : t.RowLabel s) l, Shaded F.τ F.deck (t.area i l) A.sku
    (m i.2) (Real.exp (w i.2)) (t.fog r) (t.block i l ∘ x)

variable [WAPI]

lemma publish (est : Estate t.kit) {k : ℝ} (small : k ≤ 2) (eq : t.E s = k*t.E r)
    {w m : t.Row → ℝ} (fit : ∀ i, w i ≤ (t.N:ℝ)^10)
    {x : t.Ω r → (t.Pair s).Label} (l : F.τ.Live F.deck x)
    (h : A.Manuscript F w m x) :
    ∃ p : Pile t s (t.Pair s),
      A.Marked w m p ∧ k * p.ht ≤ (∑ z ∈ F.τ.roots, z.ht) ∧
      F.τ.H F.deck x ≤ k * p.e + t.eps^16 := by
  obtain ⟨α,d,z,ht,e,inj,h⟩ := mint_shaded' est F.good (l.map (t.pages s)) (fun i => h i.1 i.2)
  let f := fun u => (t.pages s).symm (fun i a => (z u i a : t.R))
  have coat (p) : Costume t.frame _ A.sku _ _ _ _ := ⟨(h p).2.1,(h p).2.2⟩
  have clear (p : t.Page s) (u) : t.lineLift s p.1 p.2 (f u) = z u p := by
    funext a
    change (t.pages s ((t.pages s).symm _) p a).valMinAbs = _
    rw [Equiv.apply_symm_apply]
    exact A.unpack a (((coat p).mono (fit _) le_rfl).fit.1 u a)
  let q : t.Reg s (t.Pair s) := ⟨(t.lab r).bundle d,f,fun u v e =>
    inj (funext fun p => (clear p u).symm.trans (by rw [e,clear]))⟩
  have tone : t.Tone s _ q := by
    intro i l
    obtain ⟨l,a,rfl⟩ := t.line_cover l
    rw [t.line_cell]
    change Hue t.frame d _ (fun u => t.pages s ((t.pages s).symm _) (i,l) a)
    simp only [Equiv.apply_symm_apply]
    exact (h (i,l)).1.by_eq fun _ _ => congrArg (fun z : t.Lane → ℤ => (z a : t.R))
  have kne : k ≠ 0 := by intro n; rw [n,zero_mul] at eq; exact (t.E_pos s).ne' eq
  refine ⟨⟨q,tone⟩,?_,?_,?_⟩
  · intro i l
    have w : t.lineLift s i l ∘ q.signal = _ := funext (clear (i,l))
    rw [w]
    exact coat (i,l)
  · have i : k * t.Ph s q = t.Ph r q := by
      rw [Ph,Ph,Stage.Z,eq,mul_assoc,div_mul_eq_div_div_swap,mul_div_cancel₀ _ kne]
      rfl
    exact i.le.trans ((packet_ht r q).ge.trans ht)
  · have i : t.Pe r q = k * t.Pe s q := by
      rw [Pe,Pe,eq,div_mul_eq_div_div_swap,mul_div_cancel₀ _ kne]
    refine (F.good.H_mono (l.map (t.pages s)) (fun _ _ h => (t.pages s).injective h)).trans
      ((sub_le_iff_le_add.mp e).trans (add_le_add ?_ (page_fee small eq)))
    exact ((packet_rate r q).trans i).le
end Item
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Dye -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Gate

variable [Spectrum.WAPI]

def Dye (d : Dial) (E : Studio (Housing.Axis d.d)) : Prop :=
  ∀ {A : Type} [Finite A] {T : SKU E.K A}
    {trim side : ℝ} {τ : E.lex.Trace} {X : Exact E.Ω}
    {k l z : Sector (Housing.Axis d.d)}
    {x : E.Ω → A → ℤ} {y : E.Ω → ℤ},
    τ.Good X → τ.Live X x → τ.Live X y →
    Clear k T trim side x → Flake l y →
    (∃ c w, z.carrier = rect c w) → Grazes k l z d.eps →
    (Nat.card A : ℝ) ≤ d.eps⁻¹ →
    0 ≤ side →
    (∀ i, side * Real.exp (T.width i) ≤ Real.exp d.eps⁻¹) →
    ∀ m [NeZero m],
    Shaded τ X z T (trim + 2*d.eps) (side * Real.exp (d.N/2))
      (d.eps^100000 * (E.D / E.Z)) (stroke z m x y)

end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.ANG.DyeTheorem -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Gate OAI.NumberTheory.RankCircuits DeskTheory.Proof Spectrum

private lemma tiny (x : ℝ) (eps : 0 < x) (big : 1000000 ≤ x⁻¹)
    (m n : ℕ) (h : (2+2)+m ≤ n) :
    x⁻¹ * x⁻¹ * (x⁻¹^2 / x⁻¹^n) ≤ x^m := by
  have hx : 1 ≤ x⁻¹ := le_trans (by norm_num) big
  have xp := inv_pos.mpr eps
  calc
    _ = x⁻¹^(2+2:ℕ) / x⁻¹^n := by rw [← mul_div_assoc,← sq,pow_add]
    _ ≤ (x⁻¹^m)⁻¹ := by
      rw [div_le_iff₀ (pow_pos xp _),← div_eq_inv_mul,le_div_iff₀ (pow_pos xp _),← pow_add]
      exact pow_le_pow_right₀ hx h
    _ = _ := by rw [← inv_pow,inv_inv]

set_option maxRecDepth 8192 in
private lemma numbers (d : Dial) (A : Type) (card : (Nat.card A : ℝ) ≤ d.eps⁻¹) :
    ∃ H : ℝ, 2 ≤ H ∧ d.eps ≤ 1/2 ∧ (d.N:ℝ) ≤ d.eps⁻¹ ∧
      (H^3)^(2 * Fintype.card (Housing.Axis d.d)) ≤ Real.exp (d.N/2) ∧
      (2 * Fintype.card (Housing.Axis d.d) : ℝ) * Nat.card A *
        spillage (2 * d.eps⁻¹) H ≤ d.eps^100000 := by
  have eps := d.eps_pos
  have large := d.d_large
  have dn := d.d_N
  have n₁ : 1 ≤ (d.N:ℝ) := le_trans (by norm_num) d.N_large
  have h₁ : 1 ≤ d.I.H := le_trans (by norm_num) d.H_large
  have es : d.eps ≤ d.s := d.eps_s.trans
    (pow_le_of_le_one d.s_pos.le (d.s_small.trans (by norm_num)) (by decide))
  have ns : (d.N:ℝ) ≤ d.s⁻¹ :=
    (le_self_pow₀ n₁ (by decide : (10000:ℕ) ≠ 0)).trans
      (d.N_n.trans (d.n_H.trans ((le_self_pow₀ h₁ (by decide : (10000:ℕ) ≠ 0)).trans d.H_s)))
  have ne : (d.N:ℝ) ≤ d.eps⁻¹ := ns.trans (inv_anti₀ d.eps_pos es)
  have hh : 2 ≤ d.eps⁻¹ ^ 100100 :=
    (le_trans (by norm_num : (2:ℝ) ≤ 1000000) (d.N_large.trans ne)).trans
      (le_self_pow₀ (n₁.trans ne) (by decide))
  have hs : d.eps ≤ 1/2 := by exact d.ord_eps_one
  have log : 0 ≤ Real.log d.eps⁻¹ := Real.log_nonneg (by exact n₁.trans ne)
  have ax : 2 * (Fintype.card (Housing.Axis d.d) : ℝ) ≤ 3*d.d := by
    simp [Housing.Axis,Housing.Tag]; linarith only [large]
  have growth : ((d.eps⁻¹ ^ 100100)^3)^(2 * Fintype.card (Housing.Axis d.d)) ≤
      Real.exp (d.N/2) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    simp only [Real.log_pow]
    push_cast
    refine (mul_le_mul_of_nonneg_right ax (by positivity)).trans ?_
    have h₁ : (2000000:ℝ)*d.d^2 ≤ d.N := by
      apply le_trans _ dn
      apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) large) (by decide : 4 ≤ (10000:ℕ)))
      have h : 2000000 ≤ (d.d:ℝ)^2 := by nlinarith only [large]
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (d.d:ℝ))]
    have h₂ : 2000000*(Real.log d.eps⁻¹)^2 ≤ d.N := by
      rcases le_total (Real.log d.eps⁻¹) (d.d:ℝ) with h|h
      · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ log h 2) (by norm_num)) h₁
      apply le_trans _ d.eps_N
      apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) (large.trans h)) (by decide : 4 ≤ (10000:ℕ)))
      have g : 2000000 ≤ (Real.log d.eps⁻¹)^2 := by nlinarith only [large,h]
      linarith only [mul_le_mul_of_nonneg_right g (sq_nonneg (Real.log d.eps⁻¹))]
    linarith only [h₁,h₂,sq_nonneg ((d.d:ℝ)-Real.log d.eps⁻¹),sq_nonneg (d.d:ℝ),sq_nonneg (Real.log d.eps⁻¹)]
  refine ⟨_,hh,hs,ne,growth,?_⟩
  unfold spillage
  have ae := ax.trans (show (3:ℝ)*d.d ≤ d.eps⁻¹ from
    le_trans (by apply le_trans _ dn; apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) large) (by decide : 2 ≤ (10000:ℕ))); nlinarith only [large]) ne)
  have big : 1000000 ≤ d.eps⁻¹ := d.N_large.trans ne
  have lin : 2*(2*d.eps⁻¹) + 8 ≤ d.eps⁻¹^2 := by nlinarith only [big]
  calc
    _ ≤ d.eps⁻¹ * d.eps⁻¹ * (d.eps⁻¹^2 / d.eps⁻¹^100100) := by
      exact mul_le_mul (mul_le_mul ae card (by positivity) (by positivity))
        (div_le_div_of_nonneg_right lin (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := tiny _ eps big 100000 100100 (by decide)

variable [WAPI] [PrismAPI] {d : Dial} {E : Studio (Housing.Axis d.d)} [IsGalois ℚ E.K]

theorem dye (est : Estate E.kit) : Dye d E := by
  intro A _ T trim side τ X k l z x y g live live' c a box grazes card sn width m _
  have eps := d.eps_pos
  obtain ⟨H,hh,hs,ne,growth,fee⟩ := numbers d A card
  refine Shaded.mono (dyed (L := 2 * d.eps⁻¹) est g (by positivity) hh sn ?_
    live live' c a box grazes eps.le hs) le_rfl (mul_le_mul_of_nonneg_left growth sn) ?_
  · intro i
    rw [mul_right_comm]
    calc _ ≤ Real.exp d.eps⁻¹ * Real.exp (d.N/2) :=
           mul_le_mul (width i) growth (by positivity) (Real.exp_pos _).le
         _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [ne])
  · rw [← mul_assoc, ← mul_assoc] 
    apply mul_le_mul_of_nonneg_right _ (div_pos E.D_pos E.Z_pos).le
    exact fee

end OAI.NumberTheory.EllipticRank.ANG
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cert.Common -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Housing Wind ANG Apex Apex.Drum

namespace Stage
variable (t : Stage)

abbrev hits := t.s⁻¹ ^ 8

def ask (A : Problem (Axis t.d)) (loss : ℝ) :=
  (1 - loss) * Real.log 2 * ∑ᶠ x, (A.sx x).mass

structure Warm (A : Problem (Axis t.d)) (loss pay : ℝ) : Prop where
  pos : 0 < pay
  small : pay ≤ t.eps
  range : A.Range (pay / 2) (2*pay)
  loss_nonneg : 0 ≤ loss
  cert : ACT.Activates A t.hits (t.ask A loss) ∨
    Hop.Activates A t.hits (t.ask A loss)

variable {t} {A : Problem (Axis t.d)} {loss pay : ℝ}

theorem tall (t : Stage) : (t.n:ℝ) ≤ t.k ∧ (t.k:ℝ) ≤ t.I.H^2 :=
  ⟨t.k_large, by
    have hl : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (x:=2) (by norm_num)]
    have hk := (div_le_iff₀ (show 0 < (t.n:ℝ) from lt_of_lt_of_le (by norm_num) t.n_large)).mp t.width_le
    have hG : 2*(t.I.G:ℝ) ≤ t.I.H :=
      (mul_le_mul t.I.G_two le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        (by rw [← sq]; exact (pow_le_pow_right₀ t.I.G_one (by decide : 2 ≤ (64:ℕ))).trans (t.I.G_le.trans t.ord_M_H))

    linarith only [hk,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) t.k),
      mul_le_mul hG t.n_H (Nat.cast_nonneg _) t.I.H_pos.le]⟩

theorem Warm.peak (h : t.Warm A loss pay) :
    (2*pay - pay/2) * (2*t.k) ≤ t.s^2 := by
  have hh := t.I.H_pos
  have hs := t.s_pos
  have a : (t.k:ℝ) ≤ t.s⁻¹ := t.tall.2.trans ((pow_le_pow_right₀ (le_trans (by norm_num) t.H_large)
    (by decide : 2 ≤ (10000:ℕ))).trans t.H_s)
  have hp : pay ≤ t.s^4 := h.small.trans (t.eps_s.trans (t.valid.md_pow (by decide)))
  have b := mul_le_mul hp a (Nat.cast_nonneg _) (pow_pos hs _).le
  rw [pow_succ, mul_assoc,mul_inv_cancel₀ hs.ne',mul_one] at b
  linarith only [b,t.valid.md_succ (by decide : 2 < 3) (by norm_num : (3:ℝ) ≤ 1000000)]

theorem Warm.ready (h : t.Warm A loss pay) :
    Drum.Ready A t.k (pay/2) (2*pay) t.hits (t.ask A loss) where
  cert := h.cert
  range := h.range
  a_pos := by linarith [h.pos]
  a_le := by linarith [h.pos]
  b_le := by linarith only [h.small,t.ord_eps_s,t.s_small]
  narrow := h.peak.trans (by exact t.valid.md_pow_one _)
  k_pos := Nat.pos_of_ne_zero (NeZero.ne _)

theorem Warm.value (h : t.Warm A loss pay)
    (E : Studio (Axis t.d)) (R I : Type) :
    (1-loss-t.s^2) * xCap E A R I t.k ≤
      val E R I t.k (pay/2) (2*pay) (t.ask A loss) := by
  let m := (2*pay - pay/2)*(2*t.k)
  have mm : 0 ≤ m := by unfold m; exact mul_nonneg (by linarith [h.pos]) (by positivity)
  have mp : m ≤ t.s^2 := h.peak
  have nn : 0 ≤ xCap E A R I t.k := by
    have := finsum_nonneg (fun x => (A.sx x).mass_pos.le)
    have := E.D_pos
    have := E.Z_pos
    unfold xCap; positivity
  calc
    _ ≤ (1-m)*(1-loss)*xCap E A R I t.k := by
      apply mul_le_mul_of_nonneg_right _ nn
      nlinarith only [mp,mul_nonneg mm h.loss_nonneg]
    _ = _ := by unfold xCap m val ask; ring

open OAI.NumberTheory.RankCircuits.DeskTheory

theorem Warm.bound (h : t.Warm A loss pay)
    {E : Studio (Axis t.d)} (s : Spirit E)
    {R I : Type} [Finite R] [Finite I]
    {τ : E.lex.Trace} {G : Exact E.Ω}
    {f : E.Ω → X A R I t.k} {g : E.Ω → Y A R}
    (few : Nat.card I * (t.k : ℝ) ≤ t.hits)
    (good : τ.Good G)
    (fx : τ.Live G f) (gy : τ.Live G g)
    (tx : ∀ r i x, Typed (A.sx x) (fun t => f t r i x))
    (ty : ∀ r y, Typed (A.sy y) (fun t => g t r y))
    {L : ℝ} (leak : xCap E A R I t.k + yCap E A R - τ.H G (fun t => (f t, g t)) ≤ L) :
    (1-loss-t.s^2) * xCap E A R I t.k ≤
      τ.H G (output A f g) + (2*t.k+1/(pay/2))*L := by
  refine (h.value E R I).trans
    ((s.lower h.ready few good fx gy tx ty).trans ?_)
  have := h.pos
  gcongr
end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Housing.Brick -/
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind Set Filter

theorem tilted {ι : Type} [Fintype ι] (f : Face ι) (c w : Mom ι)
    (hc : f c = 1) (hw : ∀ i, 0 < w i) (h : w none < c none) :
    ∃ K : Sector ι, ∀ p, p ∈ K.cone ↔
      0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i := by
  let P (p : Mom ι) := 0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i
  let S := {s | P (dir s)}
  have pol : Poly S := by
    have heq : S = side (-f) ∩ ⋂ i,
        side ((c i - w i) • f - coord i) ∩ side (coord i - (c i + w i) • f) := by
      ext s
      simp [S, P, side, abs_le]
      exact fun _ => forall_congr' fun i => by
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [heq]
    exact .inter (.side _) (.iInter fun _ => .inter (.side _) (.side _))
  have cmp : IsCompact S := by
    let R : Slope ι := fun i =>
      (|c (some i)| + w (some i)) / (c none - w none)
    apply (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset pol.isClosed
    intro s hs
    have hb (i) : |s i| ≤ R i := by
      have hi := hs.2 (some i)
      have hn := hs.2 none
      rw [dir_some] at hi
      rw [dir_none] at hn
      dsimp [R]
      have : f (dir s) ≤ (c none - w none)⁻¹ := by rw [← one_div,le_div_iff₀ (sub_pos.mpr h)]; linarith only [(abs_le.mp hn).1]
      have a : |s i| ≤ (|c (some i)| + w (some i)) * f (dir s) := by
        rw [abs_le]
        constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,
          mul_le_mul_of_nonneg_left (le_abs_self (c (some i))) hs.1,
          mul_le_mul_of_nonneg_left (neg_le_abs (c (some i))) hs.1]
      rw [div_eq_mul_inv]
      exact a.trans (mul_le_mul_of_nonneg_left this (add_nonneg (abs_nonneg _) (hw _).le))
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  have normalize (p : Mom ι) (hp : 0 < p none) :
      dir (slope p) = (p none)⁻¹ • p := by
    rw [eq_inv_smul_iff₀ hp.ne', smul_dir_slope hp.ne']
  have sol : (interior S).Nonempty := by
    have hp := (hw none).trans h
    let U := {s | 0 < f (dir s)} ∩
      ⋂ i, {s | |dir s i - f (dir s) * c i| < f (dir s) * w i}
    have hf : Continuous (fun s => f (dir s)) := f.continuous.comp continuous_dir
    have hi (i : Option ι) : Continuous (fun s => dir s i) :=
      (continuous_apply i).comp continuous_dir
    have ho : IsOpen U := (isOpen_lt continuous_const hf).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt
        ((hi i).sub (hf.mul continuous_const)).abs (hf.mul continuous_const))
    have sub : U ⊆ S := fun s hs =>
      ⟨le_of_lt hs.1, fun i => le_of_lt (mem_iInter.mp hs.2 i)⟩
    refine ⟨slope c, interior_maximal sub ho ?_⟩
    simp [U, normalize c hp, hc, hp, hw]
  have hom (p : Mom ι) (hp : P p) (a : ℝ) (ha : 0 ≤ a) : P (a • p) := by
    simp only [P, map_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg ha hp.1, fun i => by
      rw [mul_assoc, mul_assoc, ←mul_sub, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (hp.2 i) ha⟩
  refine ⟨⟨S,pol,cmp,sol⟩, fun p => ?_⟩
  constructor
  · rintro ⟨a,ha,s,hs,rfl⟩
    exact hom _ hs _ ha
  · intro hp
    rcases hp.1.eq_or_lt with hf | hf
    · have : p = 0 := by
        ext i
        simpa [←hf] using hp.2 i
      rw [this]
      exact Sector.zero_mem_cone _
    have hn : 0 < p none := by linarith only [(abs_le.mp (hp.2 none)).1,mul_lt_mul_of_pos_left h hf]
    rw [Sector.cone_iff hn]
    change P (dir (slope p))
    rw [normalize p hn]
    exact hom _ hp _ (inv_nonneg.mpr hn.le)

def Brick.chi {d} (b : Brick d) : Face (Axis d) :=
  b.shift b.active • coord (some (.inr b.active))

theorem Brick.chi_apply {d} (b : Brick d) (p : Momentum d) :
    b.chi p = b.travel p := by simp [chi, travel, mul_comm]

variable {e : Env} {b : Brick e.d} {p : Momentum e.d}

theorem GoodBrick.cone (hb : GoodBrick e b) (v : e.Valid) :
    p ∈ (brickSector e b).cone ↔ BrickCone e b p := by
  let c : Momentum e.d
    | none => e.delta
    | some (.inr i) => b.shift i
    | some (.inl i) => b.box.c i
  let w : Momentum e.d
    | none => e.delta * e.s^10
    | some (.inr _) => e.eps * e.s^10
    | some (.inl i) => b.box.w i / 2
  have hc : b.chi c = 1 := by
    rw [Brick.chi_apply]
    change b.shift b.active * b.shift b.active = 1
    rw [← sq,← sq_abs,hb.step,one_pow]
  have hw : ∀ i, 0 < w i
    | none => mul_pos v.delta_pos (pow_pos v.s_pos _)
    | some (.inr _) => mul_pos v.eps_pos (pow_pos v.s_pos _)
    | some (.inl i) => half_pos (hb.solid v i)
  obtain ⟨K,hK⟩ := tilted b.chi c w hc hw
    (show e.delta * e.s^10 < e.delta by exact mul_lt_of_lt_one_right v.delta_pos (pow_lt_one₀ v.s_pos.le (v.md_s.trans_lt (by norm_num)) (by decide)))
  have h (q) : q ∈ K.cone ↔ BrickCone e b q := by
    rw [hK, Brick.chi_apply]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁, by rw [mul_assoc]; exact h₂ none,
        fun i => by rw [mul_assoc]; exact h₂ (some (.inr i)),
        fun i => h₂ (some (.inl i))⟩
    · intro hq
      refine ⟨hq.travel_nonneg, fun
        | none => by simpa only [c,w, mul_assoc] using hq.vertical
        | some (.inr i) => by simpa only [c,w, mul_assoc] using hq.tags i
        | some (.inl i) => hq.ball i⟩
  rw [brickSector, zoneOf_eq h]
  exact h p

theorem BrickCone.vertical_hi (hp : BrickCone e b p) (v : e.Valid) :
    p none ≤ 2 * e.delta * b.travel p := by
  have : e.s^10 ≤ 1 := by exact v.md_pow_one _
  linarith only [(abs_le.mp hp.vertical).2,
    mul_le_of_le_one_right (mul_nonneg hp.travel_nonneg v.delta_pos.le) this]

theorem GoodBrick.far_slope (hb : GoodBrick e b) (v : e.Valid)
    {q : Slope (Axis e.d)} (hq : q ∈ brickSector e b) :
    4 * (e.d : ℝ) < |q (.inr b.active)| := by
  rw [← Sector.dir_mem_cone, hb.cone v] at hq
  have hn := hq.vertical_hi v
  rw [dir_none, Brick.travel, dir_some] at hn
  have hn' := hn.trans (le_abs_self _)
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) v.delta_pos),abs_mul,hb.step,mul_one] at hn'
  by_contra! h
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*e.delta by have := v.delta_pos; positivity)
  have d : e.delta ≤ e.s^20 := mul_le_of_le_one_left (pow_pos v.s_pos _).le v.md_eps1
  have b := mul_le_mul_of_nonneg_left d v.d_real_pos.le
  have u := v.md_dim (by decide : 0 < 20)
  rw [pow_zero] at u
  linarith only [hn',a,b,u,pow_pos v.s_pos 20,mul_pos v.d_real_pos v.delta_pos]

theorem GoodBrick.disjoint (hb : GoodBrick e b) (v : e.Valid)
    {x : Cell e.d} (hx : GoodCell e x) :
    Disjoint (brickSector e b : Set (Slope (Axis e.d)))
      (cellSector e x : Set (Slope (Axis e.d))) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  linarith only [hb.far_slope v hq,hx.slope_tag v hq' b.active,v.d_lo]

end OAI.NumberTheory.EllipticRank.Housing
end
end

/- OAI.NumberTheory.EllipticRank.Housing.Pin -/
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank.Wind Set

structure Ride (e : Env) (q : Momentum e.d) (a : Tags) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  low : 0 ≤ q none
  high : q none ≤ T * e.eps * e.s^10
  tags (i) : |q (some (.inr i)) - T * a i| ≤ T * e.eps * e.s^9

def Locked (e : Env) (a : Tags) (i : Tag) (T : ℝ) : Prop :=
  T ≤ 2 ∧ |T - 1| * |a i| ≤ e.eps / e.s

variable {e : Env} {p q r z : Momentum e.d} {a b : Tags} {i j : Tag}
variable {T U : ℝ} {x y : Cell e.d}

structure Bridge (e : Env) (x y : Cell e.d) (p q r z : Momentum e.d) : Prop where
  bounded (i : Tag) : |x.tag i| ≤ e.d
  left : CellCone e x p
  right : CellCone e y z
  add : p + q + r = z
  unit : z none = 1

theorem Bridge.swap (h : Bridge e x y p q r z) : Bridge e x y p r q z :=
  {h with add := by rw [add_right_comm, h.add]}

structure Mark (e : Env) (x y : Cell e.d) (a b : Tags) (i : Tag) : Prop where
  far : e.eps / e.s^3 ≤ |a i|
  shift : y.tag i - x.tag i = a i
  other : b i = 0

private theorem drift (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) {L : ℝ} (hl : 1 ≤ L) (ht : T ≤ L) (hu : U ≤ L) :
    |T - 1| * |a i| ≤ e.eps / e.s * L / 2 := by
  let k : Option (Axis e.d) := some (.inr i)
  have add (d) : p d + q d + r d = z d := congrFun h.add d
  have hv : p none ≤ 1 := by linarith only [add none,h.unit,hq.low,hr.low]
  have hv' : |(p none - 1)*x.tag i| ≤ e.eps * L := by
    rw [show p none - 1 = -(q none + r none) by linarith [add none,h.unit]]
    rw [abs_mul,abs_neg,abs_of_nonneg (add_nonneg hq.low hr.low)]
    have a := mul_le_mul_of_nonneg_right (add_le_add hq.high hr.high) v.d_real_pos.le
    apply (mul_le_mul_of_nonneg_left (h.bounded i) (add_nonneg hq.low hr.low)).trans
    apply a.trans
    have b := v.md_dim (by decide : 0 < 10)
    rw [pow_zero] at b
    have he := v.eps_pos
    have hs := v.s_pos
    have hd := v.d_real_pos
    have hL : 0 ≤ L := zero_le_one.trans hl
    linarith only [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ e.eps * e.s^10 * e.d),
      mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ e.eps * e.s^10 * e.d),
      mul_le_mul_of_nonneg_right b (mul_nonneg he.le hL),
      mul_nonneg (by positivity : 0 ≤ e.eps * e.s^10) hL,mul_nonneg he.le hL]
  have h₁ : |p k - p none * x.tag i| ≤ e.eps * L := by
    apply (h.left.tags i).trans
    linarith only [mul_le_mul_of_nonneg_right hv v.eps_pos.le,
      mul_le_mul_of_nonneg_right hl v.eps_pos.le,v.eps_pos]
  have h₂ : |q k - T * a i| ≤ e.eps * L := by
    apply (hq.tags i).trans
    exact (mul_le_of_le_one_right (mul_nonneg hq.nonneg v.eps_pos.le) (v.md_pow_one _)).trans
      ((mul_le_mul_of_nonneg_right ht v.eps_pos.le).trans_eq (mul_comm ..))
  have h₃ : |r k| ≤ e.eps * L := by
    have hi := hr.tags i
    rw [hm.other, mul_zero, sub_zero] at hi
    exact hi.trans ((mul_le_of_le_one_right (mul_nonneg hr.nonneg v.eps_pos.le) (v.md_pow_one _)).trans
      ((mul_le_mul_of_nonneg_right hu v.eps_pos.le).trans_eq (mul_comm ..)))
  have h₄ : |z k - y.tag i| ≤ e.eps * L := by
    have a := h.right.tags i
    rw [h.unit,one_mul] at a
    apply a.trans
    linarith only [mul_le_mul_of_nonneg_right hl v.eps_pos.le,v.eps_pos]
  have h₅ : |(T - 1)*a i| ≤ 5 * e.eps * L := by
    rw [abs_le] at hv' h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith only [hv', h₁, h₂, h₃, h₄, hm.shift, add k]
  rw [← abs_mul]
  exact h₅.trans (by
    have hL := zero_lt_one.trans_le hl
    have he := v.eps_pos
    have hs := v.s_pos
    field_simp
    linarith only [v.md_s])

private theorem pin_big (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) (hu : U ≤ T) :
    T ≤ 2 := by
  by_contra! ht
  have hab : T/2 ≤ |T-1| := by linarith only [ht,le_abs_self (T-1)]
  have hd := drift v h hq hr hm (by linarith : 1 ≤ T) le_rfl hu
  have ha := mul_le_mul hab hm.far (div_pos v.eps_pos (pow_pos v.s_pos _)).le (abs_nonneg _)
  have hs := v.s_pos
  have hT : 0 < T := by linarith
  have hlt : e.s^3 < e.s := by
    linarith only [hs,v.md_succ (by decide : 1 < 3) (by norm_num : (2:ℝ) ≤ 1000000),pow_one e.s]
  linarith only [ha,hd,mul_lt_mul_of_pos_left (div_lt_div_of_pos_left v.eps_pos
    (pow_pos hs _) hlt) hT]

private theorem pin_little (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) (ht : T ≤ 2) (hu : U ≤ 2) :
    Locked e a i T := by
  refine ⟨ht, ?_⟩
  have hd := drift v h hq hr hm one_le_two ht hu
  linarith

theorem pin_two (v : e.Valid) (h : Bridge e x y p q r z)
    (hq : Ride e q a T) (hr : Ride e r b U)
    (hm : Mark e x y a b i) (hn : Mark e x y b a j) :
    Locked e a i T ∧ Locked e b j U := by
  obtain ⟨ht,hu⟩ : T ≤ 2 ∧ U ≤ 2 := by
    rcases le_total U T with hu | ht
    · have ht := pin_big v h hq hr hm hu
      exact ⟨ht,hu.trans ht⟩
    · have hu := pin_big v h.swap hr hq hn ht
      exact ⟨ht.trans hu,hu⟩
  exact ⟨pin_little v h hq hr hm ht hu, pin_little v h.swap hr hq hn hu ht⟩

theorem pin_one (v : e.Valid) (hx : GoodCell e x)
    (hp : CellCone e x p) (hz : CellCone e y z) (ha : p + q = z) (hu : z none = 1)
    (hq : Ride e q a T)
    (hf : e.eps / e.s^3 ≤ |a i|) (hs : y.tag i - x.tag i = a i) :
    Locked e a i T := by
  have h : Bridge e x y p q 0 z := ⟨hx.tag_bdd, hp, hz, by simpa, hu⟩
  have hr : Ride e 0 0 0 := ⟨le_rfl, le_rfl, by simp, by simp⟩
  have hm : Mark e x y a 0 i := ⟨hf,hs,rfl⟩
  exact pin_little v h hq hr hm (pin_big v h hq hr hm hq.nonneg) zero_le_two

theorem Ride.small (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2) :
    |q none| ≤ e.s ^ 9 * e.eps := by
  rw [abs_of_nonneg hq.low]
  apply hq.high.trans
  linarith only [mul_le_mul_of_nonneg_right ht (mul_pos v.eps_pos (pow_pos v.s_pos 10)).le,
    mul_le_mul_of_nonneg_right (v.md_succ (by decide : 9 < 10)
      (by norm_num : (2:ℝ) ≤ 1000000)) v.eps_pos.le]

theorem Ride.end_height (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2)
    (ha : (p + q) none = 1) :
    |p none - 1| ≤ e.eps := by
  have : p none - 1 = -q none := by
    rw [Pi.add_apply] at ha
    linarith
  rw [this,abs_neg]
  exact (hq.small v ht).trans (mul_le_of_le_one_left v.eps_pos.le (v.md_pow_one _))

theorem Ride.end_height₂ (hq : Ride e q a T) (hr : Ride e r b U)
    (v : e.Valid) (ht : T ≤ 2) (hu : U ≤ 2) (ha : (p + q + r) none = 1) :
    |p none - 1| ≤ e.eps := by
  have : p none - 1 = -(q none + r none) := by
    simp at ha
    linarith
  rw [this]
  rw [abs_neg]
  apply (abs_add_le _ _).trans
  have h := v.md_succ (by decide : 0 < 9) (by norm_num : (2:ℝ) ≤ 1000000)
  rw [pow_zero] at h
  linarith only [hq.small v ht,hr.small v hu,mul_le_mul_of_nonneg_right h v.eps_pos.le]

theorem Ride.transfer (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2)
    {c w : ℝ} (hw : 0 < w)
    (k : Option (Axis e.d))
    (err : |q k - q none * c| ≤ e.guard * w / 10)
    (hp : |p none - 1| ≤ e.eps) (hp' : |p k - p none * c| ≤ p none * ((1-e.guard)*w/2))
    (step : p + q = z ∨ z + q = p) :
    |z k - z none * c| < z none * (w/2) := by
  have pp : 1/2 ≤ p none := by
    have he : e.eps ≤ 1/2 := by exact v.md_e_small
    linarith only [(abs_le.mp hp).1,he]
  have qs : |q none| ≤ e.guard/10 := by
    apply (hq.small v ht).trans
    unfold Env.guard
    linarith only [mul_le_of_le_one_right (pow_pos v.s_pos 9).le v.md_eps1,
      v.md_succ (by decide : 5 < 9) (by norm_num : (10:ℝ) ≤ 1000000)]
  rcases step with he|he
  · rw [←he, Pi.add_apply, Pi.add_apply]
    rw [abs_lt]
    constructor <;> linarith only [(abs_le.mp err).1,(abs_le.mp err).2,
      (abs_le.mp hp').1,(abs_le.mp hp').2,mul_le_mul_of_nonneg_right pp (mul_pos v.guard_pos hw).le,
      mul_le_mul_of_nonneg_right (abs_le.mp qs).1 hw.le,
      mul_le_mul_of_nonneg_right (abs_le.mp qs).2 hw.le,mul_pos v.guard_pos hw]
  · rw [show z = p-q by rw [←he, add_sub_cancel_right], Pi.sub_apply, Pi.sub_apply]
    rw [abs_lt]
    constructor <;> linarith only [(abs_le.mp err).1,(abs_le.mp err).2,
      (abs_le.mp hp').1,(abs_le.mp hp').2,mul_le_mul_of_nonneg_right pp (mul_pos v.guard_pos hw).le,
      mul_le_mul_of_nonneg_right (abs_le.mp qs).1 hw.le,
      mul_le_mul_of_nonneg_right (abs_le.mp qs).2 hw.le,mul_pos v.guard_pos hw]

theorem Ride.transferTag (hq : Ride e q a T) (v : e.Valid) (ht : T ≤ 2)
    (hp : |p none - 1| ≤ e.eps) (hc : CellCone e x p e.guard)
    (step : p + q = z ∨ z + q = p) (hi : a i = 0) (hb : |x.tag i| ≤ e.d) :
    |z (some (.inr i)) - z none * x.tag i| < z none * (e.eps/2) := by
  have htag := hq.tags i
  rw [hi,mul_zero,sub_zero] at htag
  exact hq.transfer v ht v.eps_pos _
    (by
      have hd := v.md_dim (by decide : 5 < 9)
      apply (abs_sub _ _).trans
      rw [abs_mul]
      have b := mul_le_mul (hq.small v ht) hb (abs_nonneg _) (mul_pos (pow_pos v.s_pos _) v.eps_pos).le
      unfold Env.guard
      linarith only [b,htag,mul_le_mul_of_nonneg_right ht (mul_pos v.eps_pos (pow_pos v.s_pos 9)).le,
        mul_le_mul_of_nonneg_right hd v.eps_pos.le,mul_pos (pow_pos v.s_pos 9) v.eps_pos]) hp (hc.tags i) step

variable {B : Brick e.d}
theorem BrickCone.ride (hq : BrickCone e B q) (v : e.Valid) (hb : GoodBrick e B) :
    Ride e q B.shift (B.travel q) where
  nonneg := hq.travel_nonneg
  low := Sector.nonneg ((hb.cone v).mpr hq)
  high := (hq.vertical_hi v).trans (by linarith only [mul_le_mul_of_nonneg_right v.md_gap hq.travel_nonneg])
  tags k := by exact (hq.tags k).trans (mul_le_mul_of_nonneg_left (v.md_pow (by decide)) (mul_nonneg hq.travel_nonneg v.eps_pos.le))

theorem GoodBrick.far_step (hb : GoodBrick e B) (v : e.Valid) :
    e.eps / e.s^3 ≤ |B.shift B.active| := by
  rw [hb.step]; exact (div_le_one (pow_pos v.s_pos _)).mpr (v.md_e1000.trans (v.md_pow (by decide)))

def Pinned (e : Env) (B : Brick e.d) (q : Momentum e.d) : Prop :=
  Locked e B.shift B.active (B.travel q)

theorem Pinned.tight (h : Pinned e B q) (hb : GoodBrick e B) :
    |B.travel q - 1| ≤ e.eps / e.s := by simpa only [hb.step, mul_one] using h.2

theorem Pinned.vertical (h : Pinned e B q) (v : e.Valid) (hb : GoodBrick e B)
    (hq : BrickCone e B q) :
    q none ∈ Icc ((1-e.s^8)*e.delta) ((1+e.s^8)*e.delta) := by
  have hd : |q none - e.delta| ≤ e.s^8 * e.delta := by
    have a := mul_le_mul_of_nonneg_right (h.tight hb) v.delta_pos.le
    rw [show |B.travel q-1| * e.delta = |(B.travel q-1)*e.delta| by rw [abs_mul, abs_of_pos v.delta_pos]] at a
    have b := mul_le_mul_of_nonneg_right h.1 (mul_pos v.delta_pos (pow_pos v.s_pos 10)).le
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,b,
      (abs_le.mp hq.vertical).1,(abs_le.mp hq.vertical).2,
      mul_le_mul_of_nonneg_right v.md_slack v.delta_pos.le,abs_of_pos v.delta_pos]
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2]

theorem pin_step (v : e.Valid) (hx : GoodCell e x) (hb : GoodBrick e B)
    (hp : CellCone e x p) (hq : BrickCone e B q) (hz : CellCone e y (p + q))
    (hu : (p + q) none = 1) (hs : y.tag B.active - x.tag B.active = B.shift B.active) :
    Pinned e B q :=
  pin_one v hx hp hz rfl hu (hq.ride v hb) (hb.far_step v) hs

variable {S : Stock e.d} {G : S.Table} {H : ℝ}
variable {x₀ z₀ : S.slot} {y₀ : S.Y}

theorem Gate.tag (hg : Gate S G) (hf : Fits e S) (he : G z₀ x₀ y₀ ≠ 0) (i : Tag) :
    ((S.place z₀).withH H).tag i - ((S.place x₀).withH H).tag i = (S.brick y₀).shift i := by
  simp only [Cell.withH_tag]; split
  · subst i; simp [hf.shift_h]
  · exact hg.tags he i

theorem Fits.good (hf : Fits e S) (v : e.Valid) (hh : |H| ≤ 1) (x : S.slot) :
    GoodCell e ((S.place x).withH H) :=
  (hf.cells _).withH v hh

theorem Gate.range (hg : Gate S G) (v : e.Valid) (hf : Fits e S) (hh : |H| ≤ 1)
    (he : G z₀ x₀ y₀ ≠ 0)
    (hp : p ∈ (cellSector e ((S.place x₀).withH H)).cone)
    (hq : q ∈ (brickSector e (S.brick y₀)).cone)
    (hz : p + q ∈ (cellSector e ((S.place z₀).withH H)).cone)
    (hu : (p + q) none = 1) :
    q none ∈ Icc ((1-e.s^8)*e.delta) ((1+e.s^8)*e.delta) := by
  have hx := hf.good v hh x₀
  have hb := hf.bricks y₀
  rw [hx.cone v] at hp
  rw [hb.cone v] at hq
  rw [(hf.good v hh z₀).cone v] at hz
  exact (pin_step v hx hb hp hq hz hu (hg.tag hf he _)).vertical v hb hq

end OAI.NumberTheory.EllipticRank.Housing
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hop.Equilibrium -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Wind Housing
open scoped Classical

namespace Stage
variable (t : Stage)

abbrev tags (i : t.Row) : Tags := fun k => t.hop i (.inr k)

set_option maxRecDepth 8192 in
theorem ride {i q} (h : q ∈ (t.fuelSite i).cone) :
    Ride t.toEnv q (t.tags i) (q none / t.v) where
  low := Sector.nonneg h
  nonneg := (t.fuel_cone h).1
  high := by
    have a : t.v ≤ t.eps*t.s^10 := by
      unfold Dial.v; rw [sq]
      exact mul_le_mul_of_nonneg_left (t.valid.md_e1000.trans (t.valid.md_pow (by decide))) t.eps_pos.le
    linarith only [mul_le_mul_of_nonneg_left a (t.fuel_cone h).1,
      div_mul_cancel₀ (q none) t.v_pos.ne']
  tags k := ((t.fuel_cone h).2 (.inr k)).trans (by
    have a := mul_nonneg (t.fuel_cone h).1 t.eps_pos.le
    have b : t.margin ≤ t.s^9 := t.valid.md_pow (by decide : 9 ≤ (100:ℕ))
    linarith only [mul_le_mul_of_nonneg_left b a,mul_nonneg a t.valid.margin_pos.le])

set_option maxRecDepth 8192 in
theorem far_H (i) : t.eps / t.s^3 ≤ |t.tags i 0| := by
  change _ ≤ |t.hop i t.Haxis|
  rw [hop,ite_eq_left rfl]
  rw [abs_mul,t.offset_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_left t.eps_pos.le (pow_pos t.s_pos _)
    (t.valid.md_pow (by decide : 3 ≤ (100:ℕ)))).trans (le_mul_of_one_le_left t.half_range.1.le (by norm_num))

theorem shift_H (i c d) :
    (t.node i d).tag 0 - (t.node (t.prev i) c).tag 0 = t.tags i 0 := by
  change t.cen _ _ t.Haxis - t.cen _ _ t.Haxis = _
  rw [cen_H,cen_H,offset_prev]
  change _ = t.hop i t.Haxis
  rw [hop,ite_eq_left rfl]; ring

theorem site_cellCone {i c p} (h : p ∈ (t.site i c).cone) :
    CellCone t.toEnv (t.node i c) p := ((t.goodNode i c).cone t.valid).mp h

set_option maxRecDepth 8192 in
theorem hop_range {p q} {i c}
    (hp : p ∈ (t.site (t.prev i) c).cone)
    (hq : q ∈ (t.fuelSite i).cone)
    (hz : p+q ∈ (t.site i c).cone)
    (h : (p+q) none = 1) :
    |q none / t.v - 1| ≤ t.s^40 := by
  have a := (pin_one t.valid (t.goodNode ..)
    (t.site_cellCone hp) (t.site_cellCone hz) rfl h (t.ride hq)
    (t.far_H i) (t.shift_H ..)).2
  change _ * |t.hop i t.Haxis| ≤ _ at a
  rw [hop, ite_eq_left rfl] at a
  rw [abs_mul,t.offset_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at a
  apply le_of_mul_le_mul_right (a.trans ?_) (mul_pos (by norm_num) t.half_range.1)
  unfold Dial.half
  have he := t.eps_pos
  have hs := t.s_pos
  field_simp
  linarith only [t.valid.md_pow_one 59]

abbrev burner (b : t.stock.Y) := brickSector t.toEnv (t.stock.brick b)

set_option maxRecDepth 8192 in
private theorem splice {i j k : t.Row} {c d : t.stock.C}
    {x y p q r}
    (hx : x ∈ (t.trimSite j c).cone) (hy : y ∈ (t.trimSite k d).cone)
    (hxv : |x none - 1| ≤ t.eps) (hyv : |y none - 1| ≤ t.eps)
    (hq : q ∈ (t.fuelSite i).cone) (hv : q none / t.v ≤ 2)
    {a s} (burn : Ride t.toEnv r a s) (hi : a 0 = 0) (hw : s ≤ 2)
    (adjx : x + q = p ∨ p + q = x)
    (adjy : y + r = p ∨ p + r = y)
    (hn : 0 ≤ p none) :
    p ∈ (t.site k c).cone := by
  rw [Sector.cone_rect (t.site_rect ..)]
  refine ⟨hn, ?_⟩
  intro m
  rw [mul_div_assoc]
  by_cases hm : m = t.Haxis
  · rw [hm, span_H, cen_H, ← t.cen_H k d]
    exact (burn.transferTag t.valid hw hyv (t.trim_tag _ _ _ hy)
      adjy hi ((t.goodNode k d).tag_bdd _)).le
  rw [t.cen_off k j c hm]
  have span := t.span_bdd c m
  have h := ((Sector.cone_rect (t.trim_rect ..)).mp hx).2 m
  rw [mul_div_assoc] at h
  refine ((t.ride hq).transfer t.valid hv
    (t.eps_pos.trans_le span.1) _ ?_ hxv h adjx).le
  have b := (t.fuel_cone hq).2 m
  simp [hop,hm] at b
  have hq' := Sector.nonneg hq
  have qv := (div_le_iff₀ t.v_pos).mp hv
  have a := mul_le_mul qv (t.cen_bdd j c m) (abs_nonneg _) (by have := t.v_pos; positivity)
  have u : t.v*t.M ≤ t.eps*t.s^100 := by
    unfold Dial.v
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (t.valid.md_epsM_s.trans (t.valid.md_pow (by decide))) t.eps_pos.le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hq']
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left span.1 t.valid.guard_pos.le) (by norm_num))
  have l := mul_le_mul_of_nonneg_right hv (mul_pos t.eps_pos t.valid.margin_pos).le
  unfold Housing.Env.margin at l b
  unfold Housing.Env.guard
  linarith only [a,b,u,l,mul_le_mul_of_nonneg_right (t.valid.md_succ (by decide : 5 < 100)
    (by norm_num : (50:ℝ) ≤ 1000000)) t.eps_pos.le]

private theorem active_mark {i} {G : t.stock.Table} (hg : Gate t.stock G)
    {L R b} (ne : G R L b ≠ 0) :
    Mark t.toEnv (t.node (t.prev i) (t.stock.color L))
      (t.node i (t.stock.color R)) (t.stock.brick b).shift (t.tags i)
      (t.stock.brick b).active := by
  have h := t.fits.bricks b
  have off : (t.stock.brick b).active ≠ 0 := by
    intro e; have a := h.step
    rw [e,t.fits.shift_h] at a
    norm_num at a
  refine ⟨h.far_step t.valid, ?_, ?_⟩
  · simp [node,off]
    exact hg.tags ne _
  · simp [tags,hop,Haxis,off]

theorem intermediate {G : t.stock.Table} (hg : Gate t.stock G)
    {L R b} (ne : G R L b ≠ 0)
    {i p q r}
    (hp : p ∈ (t.trimSite (t.prev i) (t.stock.color L)).cone)
    (hq : q ∈ (t.fuelSite i).cone)
    (hr : r ∈ (t.burner b).cone)
    (hz : p+q+r ∈ (t.trimSite i (t.stock.color R)).cone)
    (hu : (p+q+r) none = 1) :
    p+q ∈ (t.site i (t.stock.color L)).cone ∧
    p+r ∈ (t.site (t.prev i) (t.stock.color R)).cone := by
  have h : Bridge t.toEnv
      (t.node (t.prev i) (t.stock.color L))
      (t.node i (t.stock.color R)) p q r (p+q+r) :=
    ⟨(t.goodNode ..).tag_bdd,
      t.site_cellCone (Sector.cone_mono (t.trim_le ..) hp),
      t.site_cellCone (Sector.cone_mono (t.trim_le ..) hz), rfl, hu⟩
  have hop := t.ride hq
  have good := t.fits.bricks b
  have burn := ((good.cone t.valid).mp hr).ride t.valid good
  have hh := t.fits.shift_h b
  obtain ⟨v,w⟩ := pin_two t.valid h hop burn
    ⟨t.far_H i,t.shift_H _ _ _,hh⟩ (t.active_mark hg ne)
  have h1 := hop.end_height₂ burn t.valid v.1 w.1 hu
  have h2 : |(p+q+r) none - 1| ≤ t.eps := by rw [hu,sub_self,abs_zero]; exact t.eps_pos.le
  exact ⟨splice t hp hz h1 h2 hq v.1 burn hh w.1 (.inl rfl) (.inr rfl)
      (add_nonneg (Sector.nonneg hp) hop.low),
    splice t hz hp h2 h1 hq v.1 burn hh w.1 (.inr <| add_right_comm ..) (.inl rfl)
      (add_nonneg (Sector.nonneg hp) burn.low)⟩
end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Hop.Cert -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Housing Wind Gems Apex
open scoped Classical

namespace Stage
variable (t : Stage)

set_option maxRecDepth 8192 in
private theorem inner_coord (i c k)
    (u y : ℝ)
    (hu : |u - t.cen (t.prev i) c k| ≤ (1-t.guard)*t.span c k / 2)
    (hy : |y - t.hop i k / t.v| ≤ t.eps * t.margin / t.v / 2) :
    |(1-t.v)*u + t.v*y - t.cen i c k| < t.span c k / 2 := by
  have fuel : |t.v*y - t.hop i k| ≤ t.eps*t.margin/2 := by
    rw [← mul_div_cancel₀ (t.hop i k) t.v_pos.ne', ← mul_sub, abs_mul]
    rw [abs_of_pos t.v_pos]
    apply (mul_le_mul_of_nonneg_left hy t.v_pos.le).trans_eq
    have := t.v_pos
    field_simp <;> ring
  have ub : |u| ≤ 10*t.M := by
    have hc := t.cen_bdd (t.prev i) c k
    have sp := t.span_bdd c k
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hc).1,(abs_le.mp hc).2,
      sp.2,t.valid.md_big,mul_nonneg t.valid.guard_pos.le (t.eps_pos.le.trans sp.1)]
  have cut : |t.v*u| ≤ t.guard*t.span c k / 10 := by
    rw [abs_mul,abs_of_pos t.v_pos]
    apply (mul_le_mul_of_nonneg_left ub t.v_pos.le).trans
    unfold Dial.v Housing.Env.guard
    linarith only [mul_le_mul_of_nonneg_left t.valid.md_epsM_s t.eps_pos.le,
      mul_le_mul_of_nonneg_left (t.valid.md_succ (by decide : 5 < 1000)
        (by norm_num : (100:ℝ) ≤ 1000000)) t.eps_pos.le,
      mul_le_mul_of_nonneg_left (t.span_bdd c k).1 (pow_pos t.s_pos 5).le]
  have cut' : |t.v*y - t.hop i k| < t.guard*t.span c k / 10 := by
    apply lt_of_le_of_lt fuel
    unfold Housing.Env.margin Housing.Env.guard
    linarith only [mul_le_mul_of_nonneg_left (t.valid.md_succ (by decide : 5 < 100)
      (by norm_num : (10:ℝ) ≤ 1000000)) t.eps_pos.le,
      mul_le_mul_of_nonneg_left (t.span_bdd c k).1 (pow_pos t.s_pos 5).le,
      mul_pos t.eps_pos (pow_pos t.s_pos 100)]
  rw [t.cen_prev]
  rw [abs_lt]; constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp cut).1,(abs_le.mp cut).2,(abs_lt.mp cut').1,(abs_lt.mp cut').2,abs_nonneg (t.v*u)]

theorem inner_mix (i c)
    (u y)
    (hu : u ∈ t.trimSite (t.prev i) c)
    (hy : y ∈ t.fuelSite i) :
    (1-t.v) • u + t.v • y ∈ interior (t.site i c : Set (Slope (Axis t.d))) := by
  rw [t.site_rect,rect_interior]
  rw [← SetLike.mem_coe, t.trim_rect] at hu
  exact fun k => inner_coord t i c k _ _ (hu k) (hy k)

variable {r : Shard} (a : Shape (t.g r))

abbrev before : t.RowLabel r ≃ t.RowLabel r :=
  Equiv.prodCongr (.refl _) t.prev

abbrev prevWire : t.Wire a ≃ t.Wire a :=
  Equiv.prodCongr t.before (.refl _)

abbrev hopAct : Problem (Axis t.d) where
  X := t.Wire a
  Y := t.RowLabel r
  Z := t.Wire a
  sx := t.air a
  sy y := t.fuelSite y.2
  sz := t.air a
  edge x y z := x = t.prevWire a z ∧ y = z.1

abbrev cert : Hop.Cert (t.hopAct a) where
  q := t.s ^ 10
  δ := t.v
  I := t.Wire a
  x := t.prevWire a
  y := Prod.fst
  z := id
  K w := t.focus a (t.prevWire a w)

open MeasureTheory

theorem trim_mass_upper (i c) : (t.trimSite i c).mass ≤ (t.site i c).mass :=
  measureReal_mono (t.trim_le i c)

private theorem cert_fiber (y : t.RowLabel r) :
    (∑ᶠ i : {i // (t.cert a).y i = y}, ((t.cert a).K i.val).mass) ≤ 2*t.mu a := by
  let j := t.prev y.2
  let e : a.slot ≃ {i // (t.cert a).y i = y} :=
    ⟨fun z => ⟨(y,z),rfl⟩,fun w => w.val.2,fun _ => rfl, by
      rintro ⟨⟨y',z⟩,h⟩
      change y' = y at h
      cases h; rfl⟩
  calc
    _ = ∑ᶠ z : a.slot, (t.trimSite j (a.cell z)).mass := by
      symm
      exact FSum.equiv e (fun _ => rfl)
    _ ≤ _ := (FSum.le (fun z : a.slot => trim_mass_upper t j (a.cell z))).trans
      (t.mass_single a j)

theorem hop_act_range :
    (t.hopAct a).Range ((1-t.s^10)*t.v) ((1+t.s^10)*t.v) := by
  rintro _ _ z ⟨rfl,rfl⟩ p hp q hq h u
  have b : |q none / t.v - 1| ≤ t.s^10 :=
    (t.hop_range hp hq h u).trans (by exact t.valid.md_pow (by decide))
  constructor <;> (first | exact (le_div_iff₀ t.v_pos).mp (by linarith only [(abs_le.mp b).1]) | exact (div_le_iff₀ t.v_pos).mp (by linarith only [(abs_le.mp b).2]))

theorem hop_cert (h : a.vol ≤ t.I.H^2) :
    (t.cert a).Valid (t.s⁻¹ ^ 8) where
  δ_pos := t.v_pos
  δ_le := by change t.v ≤ t.s^10; exact (pow_le_of_le_one t.eps_pos.le t.valid.md_eps1 (by decide : (2:ℕ) ≠ 0)).trans (t.valid.md_e1000.trans (t.valid.md_pow (by decide)))
  q_le := by change t.s^10 ≤ _; exact (pow_le_of_le_one t.s_pos.le t.valid.md_one (by decide)).trans (t.s_small.trans (by norm_num))
  range := t.hop_act_range a
  match_edge _ := ⟨rfl,rfl⟩
  diagonal i j y e := by
    have : i = j := (t.prevWire a).injective e.1
    subst j; exact ⟨rfl,e.2.symm⟩
  subset _ := t.trim_le ..
  mix _ u hu y hy := t.inner_mix _ _ _ _ hu hy
  load y := by
    refine (mul_le_mul_of_nonneg_left (cert_fiber t a y) (by positivity)).trans ?_
    change _ ≤ t.s ^ 10 * (t.fuelSite y.2).mass / t.v
    rw [t.mu_eq]
    have hs := t.s_pos
    have he := t.eps_pos
    have hv := t.v_pos
    have b : t.I.H^2 ≤ t.s⁻¹ := (pow_le_pow_right₀ (le_trans (by norm_num) t.H_large)
      (by decide : 2 ≤ (10000:ℕ))).trans t.H_s
    have c := mul_le_mul (h.trans b) (t.W_fuel y.2) t.W_pos.le (inv_pos.mpr hs).le
    have d := (div_le_self (mul_nonneg a.vol_nonneg t.W_pos.le) t.width_ge).trans c
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2))
      (pow_pos (inv_pos.mpr hs) 8).le).trans
    rw [le_div_iff₀ hv]
    have u : 2*t.eps*t.v ≤ t.s^19 := by
      apply le_trans _ (t.valid.md_succ (by decide : 19 < 1000) (by norm_num : (2:ℝ) ≤ 1000000))
      linarith only [mul_le_of_le_one_right he.le (show t.v ≤ 1 from pow_le_one₀ he.le t.valid.md_eps1),t.valid.md_e1000]
    have a' := mul_le_mul_of_nonneg_right u (Sector.mass_pos (t.fuelSite y.2)).le
    field_simp
    linarith only [a']

theorem hop_activates (h : a.vol ≤ t.I.H^2) :
    Hop.Activates (t.hopAct a) (t.s⁻¹ ^ 8)
      ((1-t.s^2) * Real.log 2 * ∑ᶠ x, (t.air a x).mass) := by
  refine ⟨_, t.hop_cert a h, ?_⟩
  have loss : 1-t.s^2 ≤ (1-10^4*t.s^10)*(1-t.s^3) := by
    have H : 10^4*t.s^10+t.s^3 ≤ t.s^2 := by
      linarith only [t.valid.md_pow (by decide : 3 ≤ 10),
      t.valid.md_succ (by decide : 2 < 3) (by norm_num : (10001:ℝ) ≤ 1000000)]
    linarith only [H,pow_pos t.s_pos 13]
  have nn : 0 ≤ ∑ᶠ x, (t.air a x).mass :=
    finsum_nonneg (fun x => (Sector.mass_pos _).le)
  have ok : 0 ≤ 1-10^4*t.s^10 := by
    have z := t.valid.md_succ (by decide : 0 < 10) (by norm_num : (10000:ℝ) ≤ 1000000)
    rw [pow_zero] at z
    linarith only [z]
  change _ ≤ (1-10^4*t.s^10)*Real.log 2 *
    (∑ᶠ w, (t.focus a (t.prevWire a w)).mass)
  calc
    _ ≤ (1-10^4*t.s^10)*(1-t.s^3)*Real.log 2 *
        ∑ᶠ x, (t.air a x).mass := by gcongr
    _ ≤ _ := by
      rw [mul_right_comm _ (1-t.s^3),mul_assoc _ (1-t.s^3)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_finsum]
      refine (FSum.le (fun x : t.Wire a => t.trim_mass x.1.2 (a.cell x.2))).trans ?_
      exact le_of_eq (FSum.equiv (t.prevWire a) (fun _ => rfl)).symm
end Stage
end OAI.NumberTheory.EllipticRank.Gate
end
end

/- OAI.NumberTheory.EllipticRank.Gate.Cert.Use -/
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Housing Wind ANG Apex Apex.Drum

namespace Stage
variable (t : Stage)

theorem warmHop {r : Shard} (a : Shape (t.g r)) (h : a.vol ≤ t.I.H^2) :
    t.Warm (t.hopAct a) (t.s^2) t.v where
  pos := t.v_pos
  small := by exact pow_le_of_le_one t.eps_pos.le t.valid.md_eps1 (by decide : (2:ℕ) ≠ 0)
  range := by
    intro x y z e p hp q hq hz hu
    refine Set.Icc_subset_Icc ?_ ?_ (t.hop_act_range a x y z e p hp q hq hz hu)
    · linarith only [mul_le_mul_of_nonneg_right ((pow_le_of_le_one t.s_pos.le t.valid.md_one (by decide : (10:ℕ) ≠ 0)).trans (t.s_small.trans (by norm_num : (1:ℝ)/1000000 ≤ 1/2))) t.v_pos.le]
    · linarith only [mul_le_mul_of_nonneg_right (t.valid.md_pow_one 10) t.v_pos.le]
  loss_nonneg := sq_nonneg _
  cert := .inr (t.hop_activates a h)

abbrev Shift := t.D × t.Row

abbrev fire (G : t.stock.Table) :=
  activation t.toEnv t.stock G (fun v : t.Shift => t.offset v.2)

theorem warmGate {G L} (h : Housing.Ready t.toEnv t.stock L G) (nn : 0 ≤ L) :
    t.Warm (t.fire G) L t.delta where
  pos := t.valid.delta_pos
  small := by exact mul_le_of_le_one_right t.eps_pos.le (t.valid.md_pow_one _)
  range := by
    rintro ⟨x,u⟩ y ⟨z,v⟩ ⟨e,g⟩
    change u = v at e; subst v
    intro p hp q hq hz hu
    refine Set.Icc_subset_Icc ?_ ?_ (h.gate.range t.valid t.fits (t.offset_le u.2)
      (show G z x y ≠ 0 from g) hp hq hz hu)
    · linarith only [mul_le_mul_of_nonneg_right ((pow_le_of_le_one t.s_pos.le t.valid.md_one (by decide : (8:ℕ) ≠ 0)).trans (t.s_small.trans (by norm_num : (1:ℝ)/1000000 ≤ 1/2))) t.valid.delta_pos.le]
    · linarith only [mul_le_mul_of_nonneg_right (t.valid.md_pow_one 8) t.valid.delta_pos.le]
  loss_nonneg := nn
  cert := by
    left
    refine h.activates (fun v : t.Shift => t.offset v.2) _ (fun _ => t.offset_le _) ?_ ?_
    · exact one_le_pow₀ t.valid.md_i
    · rw [Nat.card_prod,Nat.cast_mul,t.sizeRow]
      have b : 2*(t.N:ℝ) ≤ t.s⁻¹ := by
        apply le_trans _ t.H_s
        apply le_trans _ (le_self_pow₀ (le_trans (by norm_num) t.H_large) (by decide))
        apply le_trans _ (t.N_n.trans t.n_H)
        apply le_trans _ (pow_le_pow_right₀ (le_trans (by norm_num) t.N_large) (by decide : 2 ≤ (10000:ℕ)))
        nlinarith only [t.N_large]
      unfold hits Housing.Env.repeatCap
      rw [one_div,←inv_pow]
      apply (mul_le_mul_of_nonneg_right (mul_le_mul t.card b (by positivity) (inv_pos.mpr t.s_pos).le)
        (pow_pos (inv_pos.mpr t.s_pos) 8).le).trans_eq
      ring

abbrev activeWires (r : Shard) (G : t.stock.Table) :
    r.label × (t.fire G).X ≃ t.Wire (t.S r) where
  toFun := fun (l,(x,(d,i))) => ((l,i),(x,d))
  invFun := fun ((l,i),(x,d)) => (l,(x,(d,i)))
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Bis := Fin ⌈t.s⁻¹^4⌉₊

theorem bis_card :
    t.s⁻¹^4 ≤ (Nat.card t.Bis:ℝ) ∧
    (Nat.card t.Bis:ℝ) ≤ 2*t.s⁻¹^4 := by
  rw [Nat.card_fin]
  have h : 1 ≤ t.s⁻¹^4 := by exact one_le_pow₀ t.valid.md_i
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]⟩

theorem bis_few : Nat.card t.Bis * (t.k : ℝ) ≤ t.hits := by
  have a := t.tall.2.trans ((pow_le_pow_right₀ (le_trans (by norm_num) t.H_large)
    (by decide : 2 ≤ (10000:ℕ))).trans t.H_s)
  apply (mul_le_mul t.bis_card.2 a (Nat.cast_nonneg _) (by have := t.s_pos; positivity)).trans
  unfold hits
  have u : 2 ≤ t.s⁻¹ := le_trans (by norm_num) t.valid.md_large
  apply le_trans _ (pow_le_pow_right₀ t.valid.md_i (by decide : 6 ≤ (8:ℕ)))
  linarith only [mul_le_mul_of_nonneg_right u (pow_pos (inv_pos.mpr t.s_pos) 5).le]

theorem S_rate (r) : (t.S r).vol ≤ (t.I.G:ℝ)^2 := by
  rw [t.vol,sq]
  exact mul_le_mul t.ratio_le t.width_le t.width_pos.le (by positivity)

def leak := t.I.H * t.delta

theorem billGate (r : Shard) (L rank : ℝ)
    (paid :
      (1-L-t.s^2) * (Nat.card t.Bis * (t.S r).vol) ≤
      Nat.card t.Bis * rank + (2*t.k+1/(t.delta/2))*(t.I.H*t.leak)) :
    (t.S r).vol ≤ rank + (L*(t.S r).vol + t.s) := by
  have h : t.s^2 * (t.S r).vol ≤ t.s/2 := by
    have a : 2*(t.I.G:ℝ)^2 ≤ t.s⁻¹ := by
      apply le_trans _ t.H_s
      apply le_trans _ (le_self_pow₀ (le_trans (by norm_num) t.H_large) (by decide))
      apply le_trans _ (t.I.G_le.trans t.ord_M_H)
      apply le_trans _ (pow_le_pow_right₀ t.I.G_one (by decide : 3 ≤ (64:ℕ)))
      rw [pow_succ' _ 2]
      exact mul_le_mul_of_nonneg_right t.I.G_two (sq_nonneg _)
    have hs := t.s_pos
    rw [← one_div,le_div_iff₀ hs] at a
    linarith only [mul_le_mul_of_nonneg_right a hs.le,mul_le_mul_of_nonneg_left (t.S_rate r) (sq_nonneg t.s)]
  have e : (2*t.k+1/(t.delta/2))*(t.I.H*t.leak) ≤ Nat.card t.Bis * (t.s/2) := by
    have hs := t.s_pos
    have hd := t.valid.delta_pos
    have a : t.I.H^2 ≤ t.s⁻¹ := (pow_le_pow_right₀ (le_trans (by norm_num) t.H_large)
      (by decide : 2 ≤ (10000:ℕ))).trans t.H_s
    have b : t.delta ≤ t.s := (mul_le_of_le_one_left (pow_pos hs 20).le t.valid.md_eps1).trans
      (pow_le_of_le_one hs.le t.valid.md_one (by decide))
    have c := mul_le_mul (t.tall.2.trans a) b hd.le (inv_pos.mpr hs).le
    rw [inv_mul_cancel₀ hs.ne'] at c
    unfold leak
    rw [show (2*t.k+1/(t.delta/2))*(t.I.H*(t.I.H*t.delta)) =
      (2*t.k*t.delta+2)*t.I.H^2 by field_simp]
    apply (mul_le_mul (by linarith only [c] : 2*t.k*t.delta+2 ≤ 4) a (sq_nonneg _) (by norm_num)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right t.bis_card.1 (by positivity : 0 ≤ t.s/2))
    field_simp
    linarith only [t.valid.md_pow (by decide : 1 ≤ 2),pow_one t.s,t.s_small]
  have nn : 0 < (Nat.card t.Bis:ℝ) := by exact (pow_pos (inv_pos.mpr t.s_pos) 4).trans_le t.bis_card.1
  apply le_of_mul_le_mul_left _ nn
  linear_combination paid + e + (Nat.card t.Bis:ℝ)*h

end Stage
namespace Theater
variable (t : Theater) (r : Shard)

theorem xCapHop (a : Shape (t.g r)) :
    xCap (t.space r) (t.hopAct a) Unit Unit t.k = a.vol := by
  rw [xCap,t.DZ]
  simp only [Nat.card_unique, Nat.cast_one, one_mul]
  rw [mul_comm _ (finsum _), t.mass_vol]
  field_simp [(t.E_pos r).ne']

theorem xCapGate (G : t.stock.Table) :
    xCap (t.space r) (t.fire G) r.label t.Bis t.k = Nat.card t.Bis * (t.S r).vol := by
  have h :
      Nat.card r.label * (∑ᶠ x, ((t.fire G).sx x).mass) =
      ∑ᶠ x, (t.air (t.S r) x).mass := by
    rw [← FSum.const]
    calc
      _ = ∑ᶠ x : r.label × (t.fire G).X, ((t.fire G).sx x.2).mass := by rw [FSum.prod]
      _ = _ := FSum.equiv (t.activeWires r G) (fun _ => rfl)
  rw [xCap,t.DZ,mul_inv_eq_iff_eq_mul₀ (t.E_pos r).ne']
  rw [mul_assoc _ _ (t.E r),mul_comm _ (t.E r),← t.mass_vol,← h]
  ring
end Theater
end OAI.NumberTheory.EllipticRank.Gate
end
end
