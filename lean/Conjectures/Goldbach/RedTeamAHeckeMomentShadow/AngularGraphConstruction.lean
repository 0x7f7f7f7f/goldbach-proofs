import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.AngularGraphPrice
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.GraphConstruction, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed to keep this proof compatible with other developments. -/
open CurveBSD CurveBSD.BSD CurveBSD.BSD.Common
open CurveBSD.BSD.P7 CurveBSD.BSD.Speed
open CurveBSD.BSD.P7.Graph

namespace DeltaShadowAngles
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
-- BSD.P7.Graph.Comb
section
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set
lemma Slot.dur_pos (z : Slot) : 0 < z.dur := sub_pos.mpr z.lt
structure Grid where
  w : ℝ
  F : ℝ
  wpos : 0 < w
  fpos : 0 < F
  wide : 1 ≤ w * F
namespace Grid
variable (g : Grid)
def n := ⌈g.w * g.F⌉₊
def d := g.w / g.n
lemma n_lower : g.w * g.F ≤ g.n := Nat.le_ceil _
lemma n_upper : g.n ≤ 2 * g.w * g.F := by
  unfold n
  linarith only [g.wide, Nat.ceil_lt_add_one (mul_pos g.wpos g.fpos).le]
lemma npos : (0:ℝ) < g.n := (mul_pos g.wpos g.fpos).trans_le g.n_lower
lemma dpos : 0 < g.d := div_pos g.wpos g.npos
lemma n_mul : (g.n : ℝ) * g.d = g.w := mul_div_cancel₀ _ g.npos.ne'
lemma d_upper : g.d ≤ 1/g.F :=
  (div_le_div_iff₀ g.npos g.fpos).mpr (by rw [one_mul]; exact g.n_lower)
lemma d_lower : 1/(2*g.F) ≤ g.d := by
  rw [d, div_le_div_iff₀ (mul_pos (by norm_num) g.fpos) g.npos]
  linarith only [g.n_upper]
variable (a : ℝ)
def slot (i : Fin g.n) : Slot where
  a := a + i.val * g.d
  b := a + (i.val + 1:ℝ) * g.d
  lt := by gcongr; exact g.dpos; exact lt_add_one _
lemma dur (i) : (g.slot a i).dur = g.d := by simp [slot, Slot.dur, add_mul]
lemma box (i) : (g.slot a i).box ⊆ Icc a (a + g.w) := by
  apply Icc_subset_Icc
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.dpos.le)
  · rw [← g.n_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) g.dpos.le)
lemma edge {i j} (h : i < j) : (g.slot a i).b ≤ (g.slot a j).a := add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show i.val+1 ≤ j.val from h)) g.dpos.le)
lemma apart {i j} (h : i ≠ j) : Disjoint (g.slot a i).core (g.slot a j).core := by
  refine Set.disjoint_left.mpr fun t hi hj => ?_
  rcases lt_or_gt_of_ne h with h|h
  · exact (g.edge a h).not_gt (hj.1.trans hi.2)
  · exact (g.edge a h).not_gt (hi.1.trans hj.2)
lemma cover {t} (ht : t ∈ Ico a (a + g.w)) : ∃ i, t ∈ (g.slot a i).box := by
  let x := (t-a)/g.d
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht.1) g.dpos.le
  have hx' : x < g.n := by
    rw [show x = (t-a)/g.d from rfl, div_lt_iff₀ g.dpos, g.n_mul]
    linarith only [ht.2]
  refine ⟨⟨⌊x⌋₊, (Nat.floor_lt hx).mpr hx'⟩, ?_, ?_⟩
  · change a + _ ≤ t
    rw [← le_sub_iff_add_le', ← le_div_iff₀ g.dpos]
    exact Nat.floor_le hx
  · change t ≤ a + _
    rw [← sub_le_iff_le_add', ← div_le_iff₀ g.dpos]
    exact (Nat.lt_floor_add_one x).le
open scoped Classical
def lost (t : ℝ) := Finset.univ.filter fun i => t ∈ (g.slot a i).box
lemma lost_card (t) : (g.lost a t).card ≤ 2 := by
  let f (i) := decide ((g.slot a i).a = t)
  have sep {i j} (hi : i ∈ g.lost a t) (hj : j ∈ g.lost a t) (h : i < j) : f i ≠ f j := by
    have hi' := (Finset.mem_filter.mp hi).2.2
    have hj' := (Finset.mem_filter.mp hj).2.1
    have h1 : (g.slot a j).a = t := hj'.antisymm (hi'.trans (g.edge a h))
    have h2 : (g.slot a i).a < t := (g.slot a i).lt.trans_le ((g.edge a h).trans hj')
    simp [f,h1,h2.ne]
  change _ ≤ (Finset.univ (α := Bool)).card
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro i hi j hj he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact sep hi hj h he
  · exact sep hj hi h he.symm
variable (B : Finset ℝ)
def keep := (B.biUnion (g.lost a))ᶜ
lemma keeps (i : g.keep a B) {t} (ht : t ∈ B) : t ∉ (g.slot a i).box :=
  fun h => Finset.mem_compl.mp i.prop (Finset.mem_biUnion.mpr
    ⟨_,ht,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
lemma loss : g.w - (g.keep a B).card * g.d ≤ B.card * 2 * (1/g.F) := by
  have h : g.n ≤ B.card * 2 + (g.keep a B).card := by
    have he := (B.biUnion (g.lost a)).card_add_card_compl
    rw [Fintype.card_fin] at he
    exact he.ge.trans (Nat.add_le_add_right
      (Finset.card_biUnion_le_card_mul _ _ 2 (fun t _ => g.lost_card a t)) _)
  rw [← g.n_mul, ← sub_mul]
  exact mul_le_mul (sub_le_iff_le_add.mpr (by exact_mod_cast h)) g.d_upper g.dpos.le
    (by positivity)
end Grid
variable {Z : Type} [Fintype Z]
def cuts (s : Z → Slot) (U : ℝ) : Finset ℝ :=
  (Finset.univ ×ˢ primes U).biUnion fun x =>
    {(s x.1).a - log (size x.2), (s x.1).b - log (size x.2)}
lemma cuts_card (s : Z → Slot) {U} (hu : 0 ≤ U) :
    (cuts s U).card ≤ (Fintype.card Z : ℝ) * U * 2 := by
  have h : (cuts s U).card ≤ (Finset.univ (α:=Z) ×ˢ primes U).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun x _ =>
      (Finset.card_insert_le ..).trans (by simp))
  rw [Finset.card_product, Finset.card_univ] at h
  exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (card_primes hu) (by positivity)) (by positivity))
lemma avoids_cuts {s : Z → Slot} {y : Slot} {z U q}
    (h : ∀ t ∈ cuts s U, t ∉ y.box)
    (hq : size q ≤ U)
    (ht : y.Touch (s z) (log (size q))) :
    y.Hit (s z) (log (size q)) := by
  have hz : (z,q) ∈ Finset.univ ×ˢ primes U :=
    Finset.mem_product.mpr ⟨Finset.mem_univ z, mem_primes.mpr hq⟩
  have ha : (s z).a - log (size q) ∉ y.box :=
    h _ (Finset.mem_biUnion.mpr ⟨(z,q),hz, Finset.mem_insert_self ..⟩)
  have hb : (s z).b - log (size q) ∉ y.box :=
    h _ (Finset.mem_biUnion.mpr ⟨(z,q),hz, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  obtain ⟨u,hu,hz⟩ := ht
  intro t ht
  constructor
  · by_contra! hn
    exact ha ⟨ht.1.trans (le_sub_iff_add_le.mpr hn),
      (sub_le_iff_le_add.mpr hz.1).trans hu.2⟩
  · by_contra! hn
    exact hb ⟨hu.1.trans (le_sub_iff_add_le.mpr hz.2),
      (sub_le_iff_le_add.mpr hn).trans ht.2⟩
structure Comb (I : Type) where
  T : Type
  [fin : Fintype T]
  slot : I × T → Slot
  wide : ∀ i, 0 < ∑ t, (slot (i,t)).dur
  apart : ∀ i t t', t ≠ t' → Disjoint (slot (i,t)).core (slot (i,t')).core
  d : I × T → ℝ
  lower : ∀ x, 1 ≤ d x
instance combTerms {I : Type} (P : Comb I) : Fintype P.T := P.fin
namespace Comb
variable {I J : Type} {F : Level} {c C : ℝ}
variable (P : Comb I) (col : Colors F I c)
def share := (Nat.card col.idx : ℝ) / F.degree
lemma enough : 1 ≤ c * share col := by
  rw [share, ← mul_div_assoc, one_le_div (by exact_mod_cast F.degree_pos), ← F.card_G]
  exact col.dense
lemma share_pos : 0 < share col :=
  lt_of_le_of_ne (by unfold share; positivity)
    (Ne.symm (right_ne_zero_of_mul (zero_lt_one.trans_le (enough col)).ne'))
lemma share_le [Nonempty I] : share col ≤ 1 := by
  rw [share, div_le_one (by exact_mod_cast F.degree_pos), ← F.card_G]
  exact_mod_cast Nat.card_le_card_of_injective _ (col.inj (Classical.ofNonempty : I))
def width (i) := ∑ t, (P.slot (i,t)).dur
def norming (i) := share col * ∑ t, P.d (i,t) * (P.slot (i,t)).dur
def moment (i) := ∑ t, P.d (i,t)^2 * (P.slot (i,t)).dur
lemma dpos (x) : 0 < P.d x := zero_lt_one.trans_le (P.lower x)
lemma norming_ge (i) : share col * P.width i ≤ P.norming col i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
    le_mul_of_one_le_left (Slot.dur_pos _).le (P.lower _))) (share_pos col).le
lemma norming_pos (i) : 0 < P.norming col i :=
  (mul_pos (share_pos col) (P.wide i)).trans_le (P.norming_ge col i)
lemma norming_one {i} (h : c ≤ P.width i) : 1 ≤ P.norming col i := by
  refine (enough col).trans (le_trans ?_ (P.norming_ge col i))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (share_pos col).le
lemma moment_pos (i) : 0 ≤ P.moment i :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Slot.dur_pos _).le)
lemma norming_le (i) : P.norming col i ≤ P.moment i := by
  have : Nonempty I := ⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.moment_pos i) (share_le col))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ =>
    mul_le_mul_of_nonneg_right (le_self_pow₀ (P.lower _) (by decide)) (Slot.dur_pos _).le))
    (share_pos col).le
abbrev Index := I × P.T
abbrev Vert := P.T × col.idx
def strip (y : I × P.Vert col) : P.Index := (y.1, y.2.1)
def vertex (y : I × P.Vert col) : Cell F :=
  ⟨P.slot (P.strip col y), col.color y.1 y.2.2⟩
lemma sum_weight (i) (d : P.Index → ℝ) :
    (∑ y, d (P.strip col (i,y)) * (P.vertex col (i,y)).vol) =
      share col * ∑ t, d (i,t) * (P.slot (i,t)).dur := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change (∑ _ : col.idx, d (i,t) * ((P.slot (i,t)).dur / F.degree)) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, share, Nat.card_eq_fintype_card]
  ring
def sides : Sides F I (P.Vert col) where
  cell := P.vertex col
  apart i y y' hn he := P.apart _ _ _ (fun h => hn (Prod.ext h (col.inj i he)))
  ρ y := P.d (P.strip col y) / P.norming col y.1
  pos _ := div_pos (P.dpos _) (P.norming_pos _ _)
  total i := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, sum_weight]
    exact div_self (P.norming_pos _ _).ne'
lemma tiled (i) : (P.sides col).Tiled i := by
  intro y y'
  by_cases h : y.1 = y'.1
  · left
    exact congrArg (fun t => P.slot (i,t)) h
  exact .inr (P.apart _ _ _ h)
lemma colored : (P.sides col).Colored col := fun y => ⟨y.2.2, rfl⟩
lemma vol (i) : ∑ y, ((P.sides col).cell (i,y)).vol ≤ P.width i := by
  have : Nonempty I := ⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.wide i).le (share_le col))
  simpa only [one_mul] using! (P.sum_weight col i (fun _ => 1)).le
lemma rho (y) (h : c ≤ P.width y.1) :
    (P.sides col).ρ y ≤ P.d (P.strip col y) :=
  div_le_self (P.dpos _).le (P.norming_one _ h)
lemma rho_sq {i} (h : c ≤ P.width i) :
    ∑ y, (P.sides col).ρ (i,y)^2 * ((P.sides col).cell (i,y)).vol ≤ P.moment i := by
  have : Nonempty I := ⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.moment_pos i) (share_le col))
  exact le_trans (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((P.sides col).pos _).le (P.rho col (i,y) h) _)
    (Cell.vol_pos _).le)) (P.sum_weight col i (fun x => P.d x ^ 2)).le
lemma recover (y) (h : P.moment y.1 ≤ C) :
    P.d (P.strip col y) ≤ (P.sides col).ρ y * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((P.norming_le col _).trans h)
    ((P.sides col).pos y).le)
  exact (div_mul_cancel₀ _ (P.norming_pos _ _).ne').ge
structure SourceOk (P : Comb I) (R X C : ℝ) : Prop where
  range : ∀ x, ∀ t ∈ (P.slot x).box, exp (-t) ∈ Icc (1-1/R) (1+1/R)
  fine : ∀ x, (P.slot x).dur ∈ Icc (1/X^C) (1/X^6)
  wide : ∀ i, 1/R ≤ P.width i
  trivial : ∀ x, P.d x = 1
structure SinkOk (P : Comb I) (c R L X C : ℝ) : Prop where
  range : ∀ x, ∀ t ∈ (P.slot x).box, exp t ∈ Icc (2*(L/C)) (C*L/2)
  fine : ∀ x, (P.slot x).dur ∈ Icc (1/X^C) (1/X^6)
  wide : ∀ i, c ≤ P.width i
  width : ∀ i, P.width i ≤ C
  sep : ∀ x y : P.Index, x.1 ≠ y.1 → Disjoint (P.slot x).core (P.slot y).core
  sup : ∀ x, P.d x ≤ C * √R
  moment : ∀ i, P.moment i ≤ C
lemma geom [Fintype J] {R L X : ℝ} {P : Comb I} {Q : Comb J}
    (s : Colors F I c) (t : Colors F J c)
    (b : Band R L X C) (hc : c ≤ C)
    (hp : P.SourceOk R X C) (hq : Q.SinkOk c R L X C)
    (avoid : ∀ x, ∀ a ∈ cuts Q.slot (C*X), a ∉ (P.slot x).box) :
    Geom (P.sides s) (Q.sides t) R L X C where
  band := b
  src _ := hp.range _
  snk _ := hq.range _
  fine_src _ := hp.fine _
  fine_snk _ := hq.fine _
  sep := by
    rintro ⟨j,y⟩ ⟨j',y'⟩ hn
    by_cases h : j = j'
    · subst j'
      exact (Q.sides t).apart _ _ _ (fun he => hn (by rw [he]))
    · exact fun _ => hq.sep _ _ h
  rho_src y := by
    change P.d _ / P.norming s y.1 ≤ _
    rw [hp.trivial, div_le_iff₀ (P.norming_pos _ _)]
    have he := (mul_le_mul_of_nonneg_left (hp.wide y.1)
      (share_pos s).le).trans (P.norming_ge s _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg b.c0.le b.r0.le))
    rw [mul_comm (share s), ← mul_assoc, mul_assoc C, mul_one_div_cancel b.r0.ne', mul_one]
    exact (enough s).trans (mul_le_mul_of_nonneg_right hc (share_pos s).le)
  rho_snk z := (Q.rho t z (hq.wide _)).trans (hq.sup _)
  rho_sq j := (Q.rho_sq t (hq.wide j)).trans (hq.moment j)
  vol j := (Q.vol t j).trans (hq.width j)
  align y z q ht := by
    refine avoids_cuts (s:=Q.slot) (z:=Q.strip t z) (avoid (P.strip s y)) ?_ ht
    obtain ⟨_,ht,hz⟩ := ht
    have hi := (b.radius (hp.range _ _ ht) (hq.range _ _ hz)).2
    rw [exp_log (size_pos q)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le)
end Comb
end CurveBSD.BSD.P7.Graph
end
end
-- BSD.P7.Graph.Density
section
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory
variable {u : ℕ} {ψ : Fin u → ℝ → ℂ} {c C R : ℝ}
structure TestBounds (c R : ℝ) (ψ : Fin u → ℝ → ℂ) : Prop where
  support (i) : Function.support (ψ i) ⊆ Icc (-c) c
  sup (i t) : ‖ψ i t‖ ≤ c * √R
  integral (i) : ∫ t, ‖ψ i t‖ ^ 2 ≤ c
  lip (i x y) : dist (ψ i x) (ψ i y) ≤ c * (√R * R) * dist x y
def thickness (ψ : Fin u → ℝ → ℂ) (t : ℝ) := √(1 + ∑ i, ‖ψ i t‖^2)
lemma thick_lower (ψ : Fin u → ℝ → ℂ) (t) : 1 ≤ thickness ψ t :=
  one_le_sqrt.mpr (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
lemma le_thick (ψ : Fin u → ℝ → ℂ) (i t) : ‖ψ i t‖ ≤ thickness ψ t :=
  le_sqrt_of_sq_le ((Finset.single_le_sum (f:=fun j => ‖ψ j t‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
namespace TestBounds
variable (h : TestBounds c R ψ)
include h
lemma high (hr : 1 ≤ R) (t) :
    thickness ψ t ≤ √(1+u*c^2) * √R := by
  have hr' := zero_le_one.trans hr
  rw [← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  rw [add_mul, one_mul]
  refine add_le_add hr ?_
  calc
    _ ≤ ∑ _ : Fin u, (c * √R)^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h.sup i t) _)
    _ = _ := by simp [mul_pow, sq_sqrt hr', mul_assoc]
variable (hc : 0 ≤ c) (hr : 0 ≤ R)
include hc hr
lemma integrable (i) : Integrable (fun t => ‖ψ i t‖^2) := by
  have hl : LipschitzWith ⟨c*(√R * R), by positivity⟩ (ψ i) :=
    LipschitzWith.of_dist_le_mul (h.lip i)
  apply (hl.continuous.norm.pow 2).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (Subset.trans ?_ (h.support i))
  intro t ht hzero
  exact ht (by simp [hzero])
lemma sample_slot (z : Slot) (hz : c*(√R * R) * z.dur ≤ 1) (i) :
    ‖ψ i z.mid‖^2 * z.dur ≤ 2 * (∫ t in z.core, ‖ψ i t‖^2) + 2*z.dur := by
  let v := ‖ψ i z.mid‖
  have hs : (∫ _ in z.core, (v^2/2 - 1)) ≤ ∫ t in z.core, ‖ψ i t‖^2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp [Slot.core]))
      ((h.integrable hc hr i).integrableOn) measurableSet_Ioo (fun t ht => ?_)
    have hd := (h.lip i z.mid t).trans ((mul_le_mul_of_nonneg_left
      (z.abs_sub_le z.mid_box (z.sub ht)) (by positivity)).trans hz)
    rw [dist_eq_norm] at hd
    have he : v ≤ ‖ψ i t‖ + 1 := by
      linarith only [show v - ‖ψ i t‖ ≤ 1 from (norm_sub_norm_le _ _).trans hd]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2, sq_nonneg (‖ψ i t‖ - 1)]
  have : volume.real z.core = z.dur := by
    simp [Slot.core, Slot.dur, Measure.real, z.lt.le]
  rw [setIntegral_const, this, smul_eq_mul] at hs
  change v^2 * _ ≤ _
  linarith only [hs]
variable (g : Grid) (hg : c*(√R * R) ≤ g.F)
include hg
lemma sample (a : ℝ) (i) :
    ∑ t, ‖ψ i (g.slot a t).mid‖^2 * g.d ≤ 2*c + 2*g.w := by
  have smp (t : Fin g.n) := h.sample_slot hc hr (g.slot a t) (by
    rw [g.dur]
    exact (mul_le_mul hg g.d_upper g.dpos.le g.fpos.le).trans
      (mul_one_div_cancel g.fpos.ne').le) i
  simp_rw [g.dur] at smp
  refine (Finset.sum_le_sum (fun t _ => smp t)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g.n_mul]
  have hi := h.integrable hc hr i
  gcongr
  rw [← integral_iUnion_fintype]
  · exact (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).trans
      (h.integral i)
  · exact fun _ => measurableSet_Ioo
  · exact fun _ _ => g.apart a
  · exact fun _ => hi.integrableOn
lemma moment (a b : ℝ) :
    ∑ t, thickness ψ ((g.slot a t).mid - b)^2 * g.d ≤ g.w + u*(2*c+2*g.w) := by
  have he (t) : (g.slot a t).mid - b = (g.slot (a-b) t).mid := by
    simp only [Slot.mid, Grid.slot]
    ring
  have ht (t) : thickness ψ t ^ 2 = 1 + ∑ i, ‖ψ i t‖^2 := sq_sqrt (by positivity)
  simp only [he, ht, add_mul, one_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g.n_mul,
    Finset.sum_comm]
  refine add_le_add le_rfl ((Finset.sum_le_sum
    (fun i _ => h.sample hc hr g hg (a-b) i)).trans ?_)
  simp [mul_add]
end TestBounds
namespace Grid
variable (g : Grid) (L : ℝ) {m : ℕ}
def base (j : Fin m) := log L - g.w/2 + 2*g.w*j.val
def stop (x : Fin m × Fin g.n) := g.slot (g.base L x.1) x.2
lemma disjointStop (x y : Fin m × Fin g.n) (h : x.1 ≠ y.1) :
    Disjoint (g.stop L x).box (g.stop L y).box := by
  have sep {i j : Fin m} (h : i < j) : g.base L i + g.w < g.base L j := by
    have he : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold base
    linarith only [mul_le_mul_of_nonneg_left he g.wpos.le,g.wpos]
  refine Set.disjoint_left.mpr fun t hx hy => ?_
  have hx' := g.box (g.base L x.1) x.2 hx
  have hy' := g.box (g.base L y.1) y.2 hy
  rcases lt_or_gt_of_ne h with h|h
  · exact (sep h).not_ge (hy'.1.trans hx'.2)
  · exact (sep h).not_ge (hx'.1.trans hy'.2)
lemma stop_cover [NeZero m] {t} (hc : c < g.w/2) (ht : |t-log L| ≤ c) :
    ∃ i, t ∈ (g.stop L ((0:Fin m),i)).box := by
  refine g.cover (g.base L (0:Fin m)) ?_
  rw [base, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero]
  rw [abs_le] at ht
  constructor <;> linarith only [hc,ht.1,ht.2]
lemma stop_range (hL : 0 < L) {M} (hm : (m : ℝ) ≤ M)
    (hc : 2 * exp (g.w + 2*g.w*M) ≤ C)
    {x : Fin m × Fin g.n} {t} (ht : t ∈ (g.stop L x).box) :
    exp t ∈ Icc (2*(L/C)) (C*L/2) := by
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hc
  obtain ⟨ha,hb⟩ := g.box (g.base L x.1) x.2 ht
  have hi := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g.wpos.le)
    (Nat.cast_nonneg (α:=ℝ) x.1.val)
  have hj := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr x.1.isLt.le).trans hm)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g.wpos.le)
  have bnd {s} (h : s ≤ g.w + 2*g.w*M) : exp s ≤ C/2 :=
    (exp_le_exp.mpr h).trans (by linarith only [hc])
  unfold base at ha hb
  constructor
  · have h := bnd (s:=log L - t) (by linarith only [ha,g.wpos,hi,hj])
    rw [exp_sub, exp_log hL, div_le_div_iff₀ (exp_pos _) (by norm_num)] at h
    rw [← mul_div_assoc, div_le_iff₀ hc']
    linarith only [h]
  · have h := bnd (s:=t - log L) (by linarith only [hb,g.wpos,hj])
    rw [exp_sub, exp_log hL, div_le_iff₀ hL] at h
    linarith only [h]
lemma stop_width (j : Fin m) :
    ∑ t, (g.stop L (j,t)).dur = g.w := by
  simp [stop, g.dur, g.n_mul]
variable (light : Fin m → Bool)
def weightOf (ψ : Fin u → ℝ → ℂ) (x : Fin m × Fin g.n) :=
  if light x.1 then thickness ψ ((g.stop L x).mid - log L) else 1
def sink (ψ : Fin u → ℝ → ℂ) : Comb (Fin m) where
  T := Fin g.n
  slot := g.stop L
  wide j := (g.stop_width L j).symm ▸ g.wpos
  apart _ _ _ := g.apart _
  d := g.weightOf L light ψ
  lower _ := by unfold weightOf; split; exact thick_lower ..; exact le_rfl
structure Space (u : ℕ) (M c w C : ℝ) : Prop where
  width : w ≤ C
  range : 2 * exp (w + 2*w*M) ≤ C
  height : √(1+u*c^2) ≤ C
  moment : w + u*(2*c+2*w) ≤ C
lemma exists_space (u : ℕ) (M c w D : ℝ) : ∃ C, D ≤ C ∧ Space u M c w C := by
  obtain ⟨C,h,h₁,h₂,h₃,h₄⟩ : ∃ C, D ≤ C ∧ w ≤ C ∧ 2*exp (w + 2*w*M) ≤ C ∧
      √(1+u*c^2) ≤ C ∧ w + u*(2*c+2*w) ≤ C := by
    simp only [← max_le_iff]
    exact ⟨_,le_rfl⟩
  exact ⟨C,h,h₁,h₂,h₃,h₄⟩
lemma sink_ok {X M} (b : Band R L X C) (hc : 0 ≤ c) (hw : c ≤ g.w)
    (hs : Space u M c g.w C) (hm : (m:ℝ) ≤ M)
    (hd : g.d ∈ Icc (1/X^C) (1/X^6)) (hg : c * (√R * R) ≤ g.F)
    (h : TestBounds c R ψ) :
    (g.sink L light ψ).SinkOk c R L X C where
  range _ _ := g.stop_range L b.l0 hm hs.range
  fine x := by
    change (g.slot (g.base L x.1) x.2).dur ∈ _
    erw [g.dur]
    exact hd
  wide j := hw.trans (g.stop_width L j).ge
  width j := (g.stop_width L j).le.trans hs.width
  sep x y hn := (g.disjointStop L x y hn).mono (Slot.sub _) (Slot.sub _)
  sup x := by
    change g.weightOf L light ψ x ≤ _
    unfold weightOf
    split
    · exact (h.high b.r1 _).trans (mul_le_mul_of_nonneg_right hs.height (sqrt_nonneg _))
    exact one_le_mul_of_one_le_of_one_le b.c1 (one_le_sqrt.mpr b.r1)
  moment j := by
    change ∑ t, g.weightOf L light ψ (j,t)^2 * (g.stop L (j,t)).dur ≤ C
    by_cases hj : light j = true
    · simp only [weightOf, hj, ↓reduceIte, stop, g.dur]
      exact (h.moment hc b.r0.le g hg _ _).trans hs.moment
    · simpa [weightOf, hj, g.stop_width] using hs.width
end Grid
end CurveBSD.BSD.P7.Graph
end
end
-- BSD.P7.Graph.Build
section
open Filter
open CurveBSD.BSD.Speed
noncomputable section
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set Filter
def left (R : ℝ) := -log (1+1/R)
def breadth (R : ℝ) := log (1+1/R) - log (1-1/R)
section
variable {R : ℝ} (hr : 4 ≤ R)
include hr
private lemma plus_minus :
    0 < 1-1/R ∧ 0 < 1+1/R ∧ 1+1/R ≤ 5/4 := by
  have hp : 0 < R := by linarith only [hr]
  have h : 1/R ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hr
  exact ⟨by linarith, by positivity, by linarith⟩
lemma in_span {t} (ht : t ∈ Icc (left R) (left R + breadth R)) :
    exp (-t) ∈ Icc (1-1/R) (1+1/R) := by
  obtain ⟨ha,hb⟩ := plus_minus hr
  obtain ⟨hl,hu⟩ := ht
  unfold left breadth at *
  constructor
  · rw [← log_le_log_iff ha (exp_pos _), log_exp]
    linarith only [hu]
  · rw [← log_le_log_iff (exp_pos _) hb.1, log_exp]
    linarith only [hl]
lemma breadth_ge : 1/R + (1/2)/R ≤ breadth R := by
  obtain ⟨ha,hb,hc⟩ := plus_minus hr
  have hp : 0 < R := by linarith only [hr]
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  calc
    _ = ((3:ℝ)/2 * (1+1/R) / R) / (1+1/R) := by field_simp; ring
    _ ≤ (2/R) / (1+1/R) := by
      gcongr
      linarith only [hc]
    _ = - ((1-1/R) / (1+1/R) - 1) := by field_simp; ring
    _ ≤ _ := by unfold breadth; linarith only [h]
end
variable {p : Plan} {c C : ℝ} {n : ℕ}
variable {w : ℝ}
structure Recipe (p : Plan) (n : ℕ) (w c C : ℝ) : Prop where
  hc : 1 ≤ c
  half : c < w/2
  space : Grid.Space p.u (p.r + 2) c w C
  bn : Band (p.R n) (nearL p n) (p.X n) C
  bf : Band (p.R n) (p.X n) (p.X n) C
  lip : c * (√(p.R n) * p.R n) ≤ p.X n ^ p.K
  fine : 2 * (p.X n ^ p.K)^3 ≤ p.X n ^ C
  loss :
    ((p.r + 2 : ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2) * 2 *
      (1/(p.X n ^ p.K)^3) ≤ (1/2) / p.R n
lemma r_le_x (b : Band (p.R n) (nearL p n) (p.X n) C) : p.R n ≤ p.X n :=
  le_trans (le_mul_of_one_le_right (p.R_pos n).le (one_le_pow₀ (p.one_le_B n))) b.upper
namespace Recipe
lemma eventually (p : Plan) (hc : 1 ≤ c) (D : ℝ) :
    ∃ w C, D ≤ C ∧ ∀ᶠ n in atTop, Recipe p n w c C := by
  let w := 2*c+2
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨C,hC,h⟩ := Grid.exists_space p.u (p.r + 2) c w (max D (3*p.K+1))
  rw [max_le_iff] at hC
  refine ⟨w,C,hC.1,?_⟩
  have hC8 : 8 ≤ C := by linarith only [hC.2,p.K_ge]
  have hC0 : 0 < C := by linarith only [hC8]
  have h1 : ∀ᶠ n in atTop, c * (√(p.X n) * p.X n) ≤ p.X n ^ p.K := by
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only [p.K_ge]
          | right; push_cast; constructor <;> linarith only [p.K_ge]
          | skip
        | positivity
        | skip
  have h2 : ∀ᶠ n in atTop, 2 * (p.X n ^ p.K)^3 ≤ p.X n ^ C := by
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only [hC.2]
          | right; push_cast; constructor <;> linarith only [hC.2]
          | skip
        | positivity
        | skip
  have h3 : ∀ᶠ n in atTop,
      ((p.r + 2 : ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2) * 2 *
        (1/(p.X n ^ p.K)^3) ≤ (1/2) / p.X n := by
    focus
      with_reducible_and_instances
        first | apply Rate.lt p.scale | apply Rate.le p.scale | apply Rate.tendsto_top p.scale
              | apply Rate.tendsto_zero p.scale | apply Rate.little p.scale | apply Rate.big p.scale
        repeat' first | apply Rate.const | apply Rate.fast | apply Rate.slow | apply Rate.mul
                      | apply Rate.div | apply Rate.pow | apply Rate.sqrt | apply Rate.add
                      | apply Rate.inv | apply Rate.sub | apply Rate.rpow
        all_goals try (change Rate ..; assumption)
      all_goals
        first
        | first | unfold LexLT | unfold LexLE
          first
          | left; push_cast; linarith only [p.K_ge]
          | right; push_cast; constructor <;> linarith only [p.K_ge]
          | skip
        | positivity
        | skip
  filter_upwards [bands p hC8,h1,h2,h3] with n b h1 h2 h3
  have := r_le_x b.1
  have := p.R_pos n
  refine ⟨hc, by unfold w; linarith only, h,b.1,b.2,?_,h2,h3.trans ?_⟩
  · refine le_trans ?_ h1
    gcongr
  · gcongr
lemma pow_hi (p : Plan) (n) : p.X n ^ 6 ≤ p.X n ^ p.K := by
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (p.one_le_X n) (by push_cast; linarith only [p.K_ge])
lemma pow_ge_one' (p : Plan) (n) : 1 ≤ p.X n ^ p.K :=
  le_trans (one_le_pow₀ (p.one_le_X n)) (pow_hi p n)
lemma pow_pos' (p : Plan) (n) : 0 < p.X n ^ p.K :=
  zero_lt_one.trans_le (pow_ge_one' p n)
variable (h : Recipe p n w c C)
include h
lemma c0 : 0 < c := zero_lt_one.trans_le h.hc
lemma width : c ≤ w := by linarith only [h.half,h.c0]
lemma allowed : c ≤ C := h.width.trans h.space.width
def grid : Grid where
  w := w
  F := p.X n ^ p.K
  wpos := h.c0.trans_le h.width
  fpos := pow_pos' p n
  wide := one_le_mul_of_one_le_of_one_le (h.hc.trans h.width) (pow_ge_one' p n)
omit h in
lemma pow_cubed (p : Plan) (n) : p.X n ^ p.K ≤ (p.X n ^ p.K)^3 :=
  le_self_pow₀ (pow_ge_one' p n) (by decide)
def thin : Grid where
  w := breadth (p.R n)
  F := (p.X n ^ p.K)^3
  wpos := lt_of_lt_of_le (by have := p.R_pos n; positivity) (breadth_ge h.bn.rr)
  fpos := (pow_pos' p n).trans_le (pow_cubed p n)
  wide := by
    have hr := p.R_pos n
    rw [← div_le_iff₀ ((pow_pos' p n).trans_le (pow_cubed p n))]
    refine le_trans ?_ (breadth_ge h.bn.rr)
    exact le_trans (one_div_le_one_div_of_le hr
      ((r_le_x h.bn).trans ((le_self_pow₀ (p.one_le_X n) (by decide)).trans
        ((pow_hi p n).trans (pow_cubed p n))))) (le_add_of_nonneg_right (by positivity))
lemma mesh {g : Grid} (hl : p.X n ^ p.K ≤ g.F) (hu : g.F ≤ (p.X n ^ p.K)^3) :
    g.d ∈ Icc (1/(p.X n)^C) (1/(p.X n)^6) :=
  ⟨le_trans (one_div_le_one_div_of_le (mul_pos (by norm_num) g.fpos)
    ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans h.fine)) g.d_lower,
   g.d_upper.trans (one_div_le_one_div_of_le (pow_pos (p.X_pos n) _) ((pow_hi p n).trans hl))⟩
def trash :=
  cuts (h.grid.stop (nearL p n) (m:=p.r)) (C * p.X n) ∪
  cuts (h.grid.stop (p.X n) (m:=2)) (C * p.X n)
lemma trash_card : h.trash.card ≤
    (p.r + 2 : ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2 := by
  have hc := (mul_pos h.bn.c0 (p.X_pos n)).le
  rw [trash]
  refine le_trans (Nat.cast_le.mpr (Finset.card_union_le ..)) ?_
  rw [Nat.cast_add]
  refine (add_le_add (cuts_card _ hc) (cuts_card _ hc)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, ← add_mul]
  gcongr
  exact h.grid.n_upper
def keep := h.thin.keep (left (p.R n)) h.trash
lemma retained :
    1/p.R n ≤ ∑ i : h.keep, (h.thin.slot (left (p.R n)) i).dur := by
  have hl : breadth (p.R n) - h.keep.card * h.thin.d ≤ (1/2) / p.R n := by
    refine (h.thin.loss (left (p.R n)) h.trash).trans (le_trans ?_ h.loss)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.trash_card (by norm_num))
      (div_pos zero_lt_one h.thin.fpos).le
  simp only [Grid.dur, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  linarith only [hl,breadth_ge h.bn.rr]
def sourceRow : Comb (Fin p.N) where
  T := h.keep
  slot x := h.thin.slot (left (p.R n)) x.2
  wide _ := (div_pos zero_lt_one (p.R_pos n)).trans_le h.retained
  apart _ _ _ hn := h.thin.apart _ (fun he => hn (Subtype.ext he))
  d _ := 1
  lower _ := le_rfl
lemma source_ok : h.sourceRow.SourceOk (p.R n) (p.X n) C where
  range _ _ ht := in_span h.bn.rr (h.thin.box _ _ ht)
  fine x := by
    change (h.thin.slot (left (p.R n)) x.2.val).dur ∈ _
    rw [Grid.dur]
    exact h.mesh (pow_cubed p n) le_rfl
  wide _ := h.retained
  trivial _ := rfl
lemma avoid (x) (t) (ht : t ∈ h.trash) : t ∉ (h.sourceRow.slot x).box :=
  h.thin.keeps _ _ x.2 ht
open scoped Classical in
def allColors (F : Level) : Colors F (Fin 2) c where
  idx := F.G
  color _ := id
  inj _ := Function.injective_id
  dense := le_mul_of_one_le_left (by positivity) h.hc
variable (ψ : Fin p.u → ℝ → ℂ)
def nearRow := h.grid.sink (nearL p n) (fun _ : Fin p.r => false) ψ
def farRow := h.grid.sink (p.X n) (fun j : Fin 2 => decide (j = 0)) ψ
variable {ψ} (test : TestBounds c (p.R n) ψ)
include test
lemma near_ok : (h.nearRow ψ).SinkOk c (p.R n) (nearL p n) (p.X n) C :=
  h.grid.sink_ok _ _ h.bn h.c0.le h.width h.space (le_add_of_nonneg_right (by norm_num))
    (h.mesh le_rfl (pow_cubed p n)) h.lip test
lemma far_ok : (h.farRow ψ).SinkOk c (p.R n) (p.X n) (p.X n) C :=
  h.grid.sink_ok _ _ h.bf h.c0.le h.width h.space (by norm_num)
    (h.mesh le_rfl (pow_cubed p n)) h.lip test
def layout (pal : Palette p n c) : Layout pal C where
  Y := h.sourceRow.Vert pal.src
  Zn := (h.nearRow ψ).Vert pal.snk
  Zf := (h.farRow ψ).Vert (h.allColors pal.F)
  s := h.sourceRow.sides pal.src
  nside := (h.nearRow ψ).sides pal.snk
  fside := (h.farRow ψ).sides (h.allColors pal.F)
  gn := Comb.geom _ _ h.bn h.allowed h.source_ok (h.near_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_left _ ht))
  gf := Comb.geom _ _ h.bf h.allowed h.source_ok (h.far_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_right _ ht))
  src := h.sourceRow.colored _
  snk := (h.nearRow ψ).colored _
  tiled := (h.farRow ψ).tiled _ _
end Recipe
structure Fits (ψ : Fin p.u → ℝ → ℂ) {pal : Palette p n c} (P : Layout pal C) : Prop where
  covers : P.fside.Covers 0 (p.X n) c
  mesh (z : P.Zf) : (P.fside.cell (0,z)).dur ≤ 1/(p.X n)^p.K
  thick (i) (z : P.Zf) :
    ‖ψ i ((P.fside.cell (0,z)).mid - log (p.X n))‖ ≤ P.fside.ρ (0,z) * C
lemma Recipe.fits (h : Recipe p n w c C) {ψ : Fin p.u → ℝ → ℂ}
    (test : TestBounds c (p.R n) ψ) (pal : Palette p n c) :
    Fits ψ (h.layout test pal) where
  covers g t ht := by
    obtain ⟨i,hi⟩ := h.grid.stop_cover (p.X n) (m:=2) h.half ht
    exact ⟨(i,g),rfl,hi⟩
  mesh z := le_trans (h.grid.dur (h.grid.base (p.X n) (0:Fin 2)) z.1).le h.grid.d_upper
  thick i z :=
    (le_thick ψ i _).trans ((h.farRow ψ).recover (h.allColors pal.F) (0,z)
      ((h.far_ok test).moment 0))
theorem layouts (p : Plan) (hc : 1 ≤ c) (D : ℝ) :
    ∃ C, D ≤ C ∧ ∀ᶠ n in atTop, ∀ pal : Palette p n c,
      ∀ ψ, TestBounds c (p.R n) ψ → ∃ P : Layout pal C, Fits ψ P := by
  obtain ⟨_,C,hd,h⟩ := Recipe.eventually p hc D
  refine ⟨C,hd,?_⟩
  filter_upwards [h] with n h using fun pal _ test => ⟨_,h.fits test pal⟩
end CurveBSD.BSD.P7.Graph
end
end

end DeltaShadowAngles
