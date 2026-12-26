import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase16
import Conjectures.Bsd.ClosureOaiPort02.OAI_Algebra_Order_MultiplicationBounds
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase03
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Joint_Exterior
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Joint_Cut
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Tensor_WireGeometry_Comparison
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Bose_Hinge
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase14
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase06
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_GWidth
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Aero_Decode -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Newton record recovery -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


def count {B : Type} (f : α → B) : ℝ := Nat.card (Set.range f)

lemma count_nn {B : Type} (f : α → B) : 0 ≤ count f := Nat.cast_nonneg _

namespace Inner

variable (d : Inner K L) (i : d.State S) {M r : ℝ}

def soft (z : Sensor K α) (M r : ℝ) :=
  (M * z.size * z.band.a + r) / i.t

def weak (z : Sensor K α) (M r : ℝ) :=
  pulse (d.price i) (soften (front S i.t z) (d.soft i z M r)) (rear S i.t z)

def leakage (z : Sensor K α) (M r : ℝ) :=
  d.trim i z - d.weak i z M r + d.soft i z M r

variable {z : Sensor K α}

lemma leakage_tendsto (hz : 0 ≤ z.size) (hm : 0 ≤ M) (hr : 0 ≤ r) (p : d.Rep S) :
    Tendsto (fun i => d.leakage i z M r) p.f (𝓝 (loss z.band M r z.size)) := by
  have hw := (d.trim_limit p hz).sub
    (d.hinge_sensor p hz (fun h => burden_pos z.band hm hr h))
  have hc : Tendsto (fun i => d.soft i z M r) p.f (𝓝 0) :=
    tendsto_const_nhds.div_atTop (high p)
  have h := hw.add hc
  rw [add_zero,loss_id z.band hm hr hz] at h
  apply h.congr
  intro i
  rw [leakage,weak,sub_sub_sub_cancel_right,pulse]
  congr 3
  simp [rear,soften,soft,burden]; ring


private lemma low_soft (hz : 0 ≤ z.size) (hm : 0 ≤ M) (hr : 0 ≤ r) :
    Low (soften (front S i.t z) (d.soft i z M r)) (rear S i.t z) := by
  rcases hz.eq_or_lt with e|e
  · rcases hr.eq_or_lt with g|g
    · right; simp [soften,soft,front,rear,Sensor.plus,Sensor.minus,← e,← g]
    · left; simpa [soften,soft,rear,← e] using div_pos g (d.tpos i)
  left
  exact lt_of_le_of_lt (neg_nonpos.mpr
    (div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hm hz) z.band.pos.le) hr) (d.tpos i).le))
    (div_pos (mul_pos e z.band.pos') (d.tpos i))


variable [Finite α] [Nonempty α]

lemma decode (hz : 0 ≤ z.size) [Fintype β] [Nonempty β]
    (f : α → β) (g : β → 𝓞 K) (hg : Function.Injective g) (he : z.read = g ∘ f)
    (hr : 0 ≤ r)
    (hb : ∀ a, d.k * Real.log (d.v (delta (fun b => d.σ (g b)) a)) ≤ r) :
    stamp (d.market i) (S.core z.plus) f ≤
      d.lens i z + coin (d.leakage i z (Nat.card β) r) := by
  let x := fun b => d.σ (g b)
  have hx : Function.Injective x := fun _ _ h => hg (Subtype.ext (d.σ.injective h))
  have h := recover (d.price i) hx (fun _ => d.integral i _) (d.low_front i hz)
    (fun a => by
      rw [d.log_w,front,soft]
      simp only [mul_neg,sub_neg_eq_add,mul_div_assoc',← add_div]
      exact div_le_div_of_nonneg_right
        ((add_le_add (hb a) le_rfl).trans (by rw [←mul_assoc,add_comm])) (d.tpos i).le)
    (d.low_soft i hz (Nat.cast_nonneg (Nat.card β)) hr) f
  rw [show x ∘ f = d.signal z by funext; simp [x,signal,he]] at h
  rw [coin_move,add_assoc,← map_add] at h
  rw [lens,add_assoc,← map_add,leakage,weak,
    show ∀ a b c : ℝ, -a + (a-b+c) = c+ -b by intros; ring]
  exact h


omit [Nonempty α] in
def dust (f : α → 𝓞 K) : ℝ :=
  letI := Fintype.ofFinite (Set.range f)
  ∑ a : Set.range f,
    |d.k * Real.log (d.v (delta (fun b : Set.range f => d.σ b.val) a))|

omit [Nonempty α] in
lemma dust_nn (f : α → 𝓞 K) : 0 ≤ d.dust f :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

omit [Nonempty α] in
@[simp] lemma dust_zero (h : d.k = 0) (f : α → 𝓞 K) : d.dust f = 0 := by simp [dust,h]

def spill (z : Sensor K α) :=
  d.leakage i z (count z.read) (d.dust z.read)

def tollLoss (z : Sensor K α) :=
  loss z.band (count z.read) (d.dust z.read) z.size

omit [Nonempty α] in
lemma spill_tendsto (hz : 0 ≤ z.size) (p : d.Rep S) :
    Tendsto (fun i => d.spill i z) p.f (𝓝 (d.tollLoss z)) :=
  d.leakage_tendsto hz (count_nn _) (d.dust_nn _) p

lemma decode_lens (hz : 0 ≤ z.size) :
    stamp (d.market i) (S.core z.plus) z.read ≤ d.lens i z + coin (d.spill i z) := by
  let := Fintype.ofFinite (Set.range z.read)
  refine (stamp_mono _ (fun a b => congrArg Subtype.val)).trans
    (d.decode i hz (Set.rangeFactorization _) _ Subtype.val_injective rfl (d.dust_nn _) ?_)
  intro a
  refine (le_abs_self _).trans ?_
  dsimp [dust]
  exact Finset.single_le_sum (f:=fun a => |d.k * Real.log (d.v (delta (fun b : Set.range z.read => d.σ b.val) a))|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

variable (m : Mean (d.Rep S)) {x : Config S K α}

lemma toll_decode (hx : x.Valid) (hz : 0 ≤ z.size) :
    d.toll m (x + record (S.core z.plus) z.read) ≤ d.toll m (x + sensor z) + d.tollLoss z :=
  d.toll_le_pay m hx.record (hx.add (good_sensor.mpr hz))
    (quote m (d.spill_tendsto hz)) (fun i => by
      rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
      exact add_le_add le_rfl (d.decode_lens i hz))

lemma toll_encode (hx : x.Valid) (hz : 0 ≤ z.size) :
    d.toll m (x + sensor z) ≤ d.toll m (x + record (S.core z.plus) z.read) := by
  rw [← d.toll_held m hz holds_record.add_left,add_right_comm]
  exact d.toll_mono m (hx.add (good_sensor.mpr hz)) good_record

lemma toll_mask_zero (hx : x.Valid) (b f c) :
    d.toll m (x + Config.mask b f c 0) = d.toll m (x + record (S.core c) f) := by
  let z : Sensor K α := ⟨b,f,c,0⟩
  have h : 0 ≤ z.size := le_rfl
  have := d.toll_decode m hx h
  rw [show d.tollLoss z = 0 from loss_zero _,add_zero] at this
  simpa [z,Sensor.plus] using le_antisymm (d.toll_encode m hx h) this


lemma decode_bit (hz : 0 ≤ z.size) (f : α → Bool)
    (he : z.read = fun i => if f i then 1 else 0) :
    stamp (d.market i) (S.core z.plus) f ≤ d.lens i z + coin (d.leakage i z 2 0) := by
  let g (b : Bool) : 𝓞 K := if b then 1 else 0
  rw [show (2:ℝ) = Nat.card Bool by simp]
  refine d.decode i hz f g ?_ he le_rfl ?_
  · rintro (_|_) (_|_) <;> simp [g]
  have h : UnitCode d.v (fun b => d.σ (g b)) :=
    ⟨fun _ => d.small _, by rintro (_|_) (_|_); all_goals simp [g]⟩
  intro a
  rw [h.delta,Real.log_one,mul_zero]
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Cut -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Two-by-two tensors with a cut

Price estimate for a cut and insertion into a leg. Adapting the
`OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing` method.
-/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor

abbrev vol (X : Type) : ℝ := log (Nat.card X)

abbrev Quad (X Y : Type) := (X × X) × (Y × Y)

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
variable {X Y R I : Type}

def flipY (q : Quad X Y) : Quad X Y := (q.1,q.2.swap)

structure Cut (v : AbsoluteValue K ℝ) (X Y R : Type) where
  left : X → Y → R → K
  right : X → Y → R → K
  vle_left : ∀ i s r, v (left i s r) ≤ 1
  vle_right : ∀ i s r, v (right i s r) ≤ 1

def Cut.eval [Fintype R] (f : Cut v X Y R) (q : Quad X Y) : K :=
  ∑ r, f.left q.1.1 q.2.1 r * f.right q.1.2 q.2.2 r

def charge (d : S → S → ℝ) (x y z w a b : S) (t u s : ℝ) : ℝ :=
  t * (d x a + d y b) + u * (d z a + d w b) + s * d a b

variable (p : QPrice S v na k)
variable [Fintype X] [Fintype Y]

section estimate
variable [Fintype R] [Nonempty X] [Nonempty Y] [Nonempty R]

lemma estimate (f : Cut v X Y R) (x y z w a b : S) :
    p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) f.eval ≤
      ↑(charge p.dist x y z w a b (vol X) (vol Y) (vol R)) := by
  classical
  rw [charge, mul_comm (vol X), mul_comm (vol Y), mul_comm (vol R), add_mul, add_mul]
  unfold vol
  simp only [WithBot.coe_add, ← p.val_wire, ← p.val_tmul]
  let A := X × Y × R
  refine p.val_le_of_pull_contract (Layout.wire a b A)
    (fun (q,s,t) =>
      ((((q.1.1,s.1),(q.1.2,t.1)),((q.2.1,s.2.1),(q.2.2,t.2.1))),s.2.2,t.2.2))
    (fun h => f.left h.2.1.1 h.2.1.2.1 h.2.1.2.2 * f.right h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (fun _ _ _ h => ⟨⟨⟨⟨h.1.1.1, fun e => congrArg Prod.fst (h.2.1 e)⟩,
      h.1.1.2, fun e => congrArg Prod.fst (h.2.2 e)⟩,
      ⟨h.1.2.1, fun e => congrArg (fun s:A => s.2.1) (h.2.1 e)⟩,
      h.1.2.2, fun e => congrArg (fun s:A => s.2.1) (h.2.2 e)⟩,
      fun e => congrArg (fun s:A => s.2.2) (h.2.1 e),
      fun e => congrArg (fun s:A => s.2.2) (h.2.2 e)⟩)
    ?_ ?_ ?_ ?_
  · refine Function.LeftInverse.injective (g := fun ((((i,r),(j,s)), (k,t), (l,u)), α, β) =>
        (((i,j),(k,l)), (r,t,α), s,u,β)) (fun _ => rfl)
  · refine Layout.Pure.mul (Layout.At.pure (s:=a) ?_) (Layout.At.pure (s:=b) ?_)
    · intro _ _ e; dsimp only; rw [e.2.1 rfl]
    · intro _ _ e; dsimp only; rw [e.2.2 rfl]
  · intro i; rw [map_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (f.vle_left ..) (v.nonneg _) (f.vle_right ..)
  · intro q
    simp [A, Fintype.sum_prod_type, wire, Cut.eval, Finset.sum_ite_irrel]

lemma estimate_flip (f : Cut v X Y R) (x y z w a b : S) :
    p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) (f.eval ∘ flipY) ≤
      ↑(charge p.dist x y w z a b (vol X) (vol Y) (vol R)) := by
  refine le_trans ?_ (estimate p f x y w z a b)
  exact p.val_pull_le _ (f:=flipY) (fun _ _ _ h => ⟨h.1,h.2.2,h.2.1⟩)
    (Function.LeftInverse.injective (g:=flipY) (fun _ => rfl))

end estimate

omit [Fintype Y] in
/-- Splice four-terminal tensor V into a leg of type X, yielding a tensor
with that outside leg still and two new legs of type Y. -/
def join (T : X × I → K) (V : Quad X Y → K)
    (r : (X × I) × Y × Y) : K :=
  ∑ j, T (j,r.1.2) * V ((r.1.1,j),r.2)

omit [Fintype Y] in
lemma join_add {V V' : Quad X Y → K} (T : X × I → K)
    (h : V + V' = tmul (wire X K) (wire Y K)) :
    join T V + join T V' = tmul T (wire Y K) := by
  classical
  funext r
  simp only [Pi.add_apply, join, ← Finset.sum_add_distrib, ← mul_add]
  simp only [← Pi.add_apply, h]
  simp [wire]

lemma val_join [Finite I] (L : Layout S I) (T : X × I → K)
    (V : Quad X Y → K) (x y z w : S) :
    p.val (((Layout.atom x X).prod L).prod (Layout.wire z w Y)) (join T V) ≤
      p.val ((Layout.atom y X).prod L) T +
      p.val ((Layout.wire x y X).prod (Layout.wire z w Y)) V := by
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom y X)
    (fun (r,j) => ((j,r.1.2),(r.1.1,j),r.2)) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.1.2⟩,⟨h.1.1.1,h.2⟩,h.1.2⟩)
    (Function.LeftInverse.injective (g:=fun ((j,i),(k,_),s) => (((k,i),s),j)) (fun _ => rfl))
    (Layout.pure_const ..) (by simp) (by simp [join])

end OAI.NumberTheory.RankCircuits.Geo
end
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Crossing -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing`. -/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ}

variable {na : Bool} {k : ℝ} (p : QPrice S v na k)
open scoped Classical

lemma finite_cross (X Y R R' : Type) [Fintype X] [Fintype Y] [Fintype R] [Fintype R']
    (f : Cut v X Y R) (g : Cut v X Y R')
    (he : f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K))
    (x y z w a b c d : S) {N t u r s : ℝ} (hN : 0 < N)
    (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hX : t = vol X / N) (hY : u = vol Y / N)
    (hR : r = vol R / N) (hR' : s = vol R' / N) :
    p.dist x y * t + p.dist z w * u ≤
      max (charge p.dist x y z w a b t u r)
          (charge p.dist x y w z c d t u s) + p.width {x,y,z,w} * log 2 / N := by
  subst t u r s
  have aux {A : Type} (h : 0 < vol A / N) : Nonempty A := by
    by_contra! he
    simp [vol] at h
  have := aux ht
  have := aux hu
  have := aux hr
  have := aux hs
  have h := le_trans
    (p.val_add_le (s:={x,y,z,w}) (by simp) ?_ f.eval (g.eval ∘ flipY))
    (add_le_add_left (max_le_max (estimate p f x y z w a b) (estimate_flip p g x y z w c d)) _)
  rw [he, p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_max] at h
  · rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
    simpa only [charge, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
      max_div_div_right hN.le] using div_le_div_of_nonneg_right h hN.le
  · refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals exact (Layout.supp_atom ..).trans (by simp)

theorem crossing (int : ∀ n : ℤ, v n ≤ 1)
    (x y z w : S) (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2)
    (a b c d : S) :
    t * p.dist x y + u * p.dist z w ≤
      max (charge p.dist x y z w a b t u √(t^2+u^2+δ))
          (charge p.dist x y w z c d t u √(t^2+u^2-δ)) := by
  obtain ⟨H,E,s, _, hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  have hN := tendsto_natCast_atTop_atTop (R:=ℝ) |>.const_mul_atTop
    (log_pos (by norm_num : (1:ℝ)<2))
  rw [mul_comm t, mul_comm u, ← add_zero (max _ _)]
  unfold charge
  apply le_of_tendsto_of_tendsto ((hx.const_mul _).add (hy.const_mul _))
    (((((hx.mul_const _).add (hy.mul_const _)).add (hp.mul_const _)).max
      (((hx.mul_const _).add (hy.mul_const _)).add (hm.mul_const _))).add
        (tendsto_const_nhds.div_atTop (a:=p.width {x,y,z,w} * log 2) hN))
  filter_upwards [hx.eventually_const_lt ht, hy.eventually_const_lt hu,
    hp.eventually_const_lt (sqrt_pos.mpr (by linarith only [hl])),
    hm.eventually_const_lt (sqrt_pos.mpr (by linarith only [hr])),
    hN.eventually (eventually_gt_atTop 0)] with n hx hy hp hm hn
  obtain ⟨B,hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F,hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine finite_cross p _ _ _ _
    ⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k,
      fun _ _ _ => int _, fun _ _ _ => int _⟩
    ⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k,
      fun _ _ _ => int _, fun _ _ _ => int _⟩ ?_
    x y z w a b c d hn hx hy hp hm ?_ ?_ ?_ ?_
  · funext ⟨⟨i,j⟩,r,s⟩
    by_cases he : r = s <;> by_cases he' : i = j <;>
      simpa [wire, Cut.eval, flipY, Factors.entry, he, he'] using
        congrArg (Int.cast : ℤ → K) (hF i j r s)
  all_goals rw [logb, div_div, vol, Nat.card_eq_fintype_card]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]

end OAI.NumberTheory.RankCircuits.Geo
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Slant -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Slanted cuts with controlled size

Following OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut; we need control in a regime of large
slope but alphabet size at most a constant times exp(abs slope).
-/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

lemma vol_nonneg (X : Type) [Finite X] [Nonempty X] : 0 ≤ vol X :=
  log_nonneg (by exact_mod_cast Nat.card_pos (α:=X))


lemma level_bound {Q b : ℕ} (hb : b+1 ≤ Q) {s : ℝ}
    (h : vol (Level Q b) - vol (Level Q (b+1)) ≤ -s) :
    vol (Level Q (b+1)) ≤ exp (log Q - s) * log Q := by
  simp only [vol, Nat.card_eq_fintype_card, card_level] at h ⊢
  have hp : (0 : ℝ) < Q.choose (b+1) := by exact_mod_cast Nat.choose_pos hb
  have hp' : (0 : ℝ) < Q.choose b := by exact_mod_cast Nat.choose_pos (by omega : b ≤ Q)
  refine (log_le_log hp (show _ ≤ (Q : ℝ) ^ (b+1) from by exact_mod_cast Nat.choose_le_pow ..)).trans ?_
  rw [log_pow]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast show 1 ≤ Q by omega))
  apply (log_le_iff_le_exp (by positivity)).mp
  have he : (Q.choose (b+1) : ℝ) * (b+1:ℕ) ≤ (Q.choose b : ℝ) * Q := by
    exact_mod_cast (Nat.choose_succ_right_eq Q b).le.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hh := log_le_log (mul_pos hp (by positivity)) he
  rw [log_mul hp.ne' (by positivity), log_mul hp'.ne' (by exact_mod_cast show Q ≠ 0 by omega)] at hh
  linarith only [h, hh]

/-- An exact cut at slant s. -/
lemma slant {K X : Type} [Field K] (v : AbsoluteValue K ℝ) [Finite X] [Nonempty X]
    {s : ℝ} (h : |s| < vol X) :
    ∃ (Y R R' : Type) (_ : Fintype Y) (_ : Nonempty Y)
      (_ : Fintype R) (_ : Nonempty R) (_ : Fintype R') (_ : Nonempty R')
      (f : Cut v X Y R) (g : Cut v X Y R'),
      vol Y ≤ exp (vol X - |s|) * vol X ∧
      vol R ≤ vol Y + s ∧ vol R' ≤ vol Y - s ∧
      f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K) := by
  classical
  let Q := Nat.card X
  let e : X ≃ Fin Q := Finite.equivFin X
  obtain ⟨b, hb, hp, hm⟩ := exists_level Q Nat.card_pos
    (show abs |s| < 1 * log Q from by rw [abs_abs, one_mul]; exact h)
  let Y := Level Q (b+1)
  let R := Level Q (b+2)
  let R' := Level Q b
  rw [one_mul] at hp hm
  have hv : vol Y ≤ exp (vol X - |s|) * vol X := level_bound (by omega) hm
  change vol R - vol Y ≤ _ at hp
  change vol R' - vol Y ≤ _ at hm
  have : Nonempty Y := nonempty_Level (by omega)
  have : Nonempty R := nonempty_Level hb
  have : Nonempty R' := nonempty_Level (by omega)
  let f : Cut v X Y R := ⟨fun i r k => create K (e i) k r,
    fun j t k => contract K (e j) t k,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩
  let g : Cut v X Y R' := ⟨fun i t k => create K (e i) t k,
    fun j r k => contract K (e j) k r,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩
  have he : f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K) := by
    funext ⟨⟨i,j⟩,r,t⟩
    change (∑ k : R, create K (e i) k r * contract K (e j) t k) +
        (create (b:=b) K (e i) * contract (b:=b) K (e j)) t r = _
    simp_rw [mul_comm (create K (e i) _ r)]
    rw [← Matrix.mul_apply, ← Matrix.add_apply, anticommutator]
    by_cases hij : i = j
    · simp [hij, Matrix.one_apply, wire, eq_comm]
    · simp [hij, wire]
  rcases abs_choice s with hs|hs
  · exact ⟨Y, R, R', inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, f,g, hv, by linarith only [hp,hs], by linarith only [hm,hs], he⟩
  · refine ⟨Y, R', R, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, g,f, hv, by linarith only [hm,hs], by linarith only [hp,hs], ?_⟩
    funext ⟨q,r,t⟩
    rw [Pi.add_apply, add_comm]
    simpa [flipY, wire, eq_comm] using congrFun he (q,t,r)

end OAI.NumberTheory.RankCircuits.Geo
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Splice -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Shaving one coordinate: wire estimate

A four-terminal version before splicing into an arbitrary moving-leg
problem. Large-slope coordinate, bounded log-size excess. Following the
splicing methods in OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing and OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.
-/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot

variable {S : Type}

def Near (d : S → S → ℝ) (site : Knot → S) (t length h η : ℝ) : Prop :=
  ∀ i j, |d (site i) (site j) - |coord t i - coord t j| * length| *
    (1 + |h|) ≤ η

variable {t length : ℝ}

private lemma Near.err {d : S → S → ℝ} {site : Knot → S} {h η : ℝ}
    (hn : Near d site t length h η)
    {A v : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ v) (hb : v ≤ A * (1+|h|))
    (i j : Knot) :
    |v * d (site i) (site j) - v * (|coord t i - coord t j| * length)| ≤ A*η := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hv]
  refine le_trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) ?_
  rw [mul_assoc, mul_comm (1 + |h|)]
  exact mul_le_mul_of_nonneg_left (hn i j) ha

section
variable {K X Y : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)
  [Fintype X] [Fintype Y]

/-- A four-terminal tensor allows both a stay and a pull bound, the
latter with prescribed slope. -/
def Routes (V : Quad X Y → K) (site : Knot → S) (t s e : ℝ) (q : Knot) : Prop :=
  ∀ (i j : Knot), j = i ∨ j = q →
    p.val ((Layout.wire (site i) (site j) X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(p.dist (site R) (site L) * vol Y + (coord t i - coord t j) * s + e)

private lemma abs_LR (ht : t ∈ Set.Icc 0 1) (i : Knot) :
    |coord t L - coord t i| = coord t i ∧ |coord t R - coord t i| = 1 - coord t i := by
  simpa [coord, Set.mem_Icc] using coord_mem ht i

/-- Ideal-coordinate estimate when q=L or R. -/
private lemma ideal (ht : t ∈ Set.Icc 0 1)
    {s r u : ℝ} {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r-u)*length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r-u)*length ≤ -s))
    (i j : Knot) (hj : j = i ∨ j = q) :
    u * (|coord t q' - coord t i| * length + |coord t q - coord t j| * length) +
        r * (|coord t i - coord t j| * length) ≤
      length * u + (coord t i - coord t j) * s := by
  rw [abs_sub_comm (coord t i)]
  rcases hj with rfl | rfl
  · rcases hq with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, sub_self, abs_zero] <;> exact le_of_eq (by ring)
  · rw [sub_self, abs_zero]
    rcases hq with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, coord]
    · linarith only [mul_le_mul_of_nonneg_right h (coord_mem ht i).1]
    · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (coord_mem ht i).2)]

private lemma by_charge (ht : t ∈ Set.Icc 0 1) {s r : ℝ} {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r-vol Y)*length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r-vol Y)*length ≤ -s))
    {site : Knot → S} {h η : ℝ} (hn : Near p.dist site t length h η)
    [Nonempty X] [Nonempty Y]
    {A : ℝ} (ha : 0 ≤ A) (hx : vol X ≤ A * (1+|h|)) (hy : vol Y ≤ A * (1+|h|))
    (hr0 : 0 ≤ r) (hr : r ≤ A * (1+|h|))
    {V : Quad X Y → K}
    (hv : ∀ x y, p.val ((Layout.wire x y X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(charge p.dist x y (site q') (site q) x y (vol X) (vol Y) r))
    : Routes p V site t s (6 * A * η) q := by
  intro i j hj
  refine (hv _ _).trans (WithBot.coe_le_coe.mpr ?_)
  have xe (k) := le_of_abs_le (hn.err ha (vol_nonneg _) hx k k)
  simp only [sub_self, abs_zero, zero_mul, mul_zero, sub_zero] at xe
  have ye := hn.err ha (vol_nonneg _) hy
  have rl := (abs_le.mp (ye R L)).1
  rw [coord, coord, sub_zero, abs_one, one_mul] at rl
  unfold charge
  linarith only [ideal ht hq i j hj, xe i, xe j, le_of_abs_le (ye q' i),
    le_of_abs_le (ye q j), rl, le_of_abs_le (hn.err ha hr0 hr i j)]

private lemma routes_zero (site : Knot → S) (t s e : ℝ) (q : Knot) :
    Routes p (0 : Quad X Y → K) site t s e q := by
  intros i j _
  rw [p.val_zero]
  exact bot_le

private lemma routes_id (ht : t ∈ Set.Icc 0 1) [Nonempty X] {s : ℝ} {q : Knot}
    (hq : (q = L ∧ vol X * length ≤ s) ∨ (q = R ∧ vol X * length ≤ -s))
    {site : Knot → S} {h η : ℝ} (hn : Near p.dist site t length h η)
    {A : ℝ} (ha : 0 ≤ A) (hx : vol X ≤ A * (1+|h|)) :
    Routes p (tmul (wire X K) (wire Unit K)) site t s (6 * A * η) q := by
  have hu : vol Unit = 0 := by simp [vol]
  apply by_charge p ht (r:=vol X) (q':=if q = L then R else L) _ hn ha hx
    (by rw [hu]; positivity) (vol_nonneg _) hx
  · intro x y
    rw [p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_add, WithBot.coe_le_coe]
    unfold charge
    change p.dist _ _ * vol X + _ * vol Unit ≤ _
    rw [hu]
    linarith only [mul_nonneg (vol_nonneg X) (add_nonneg (p.dist_nonneg x x) (p.dist_nonneg y y))]
  · rcases hq with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [hu,h]

end

/-- Four-terminal decomposition. Error coefficient uniform as absolute
target slope grows, provided the input leg log-size stays within the
same scale plus a constant. -/
lemma splice (ht : t ∈ Set.Icc 0 1) (hl : 0 ≤ length) {C : ℝ} (hc : 0 ≤ C) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
      {na : Bool} {k : ℝ} (p : QPrice S v na k) [Fintype X] [Nonempty X]
      {site : Knot → S} {h η : ℝ}, Near p.dist site t length h η → vol X ≤ C + |h| →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
        V + V' = tmul (wire X K) (wire Y K) ∧
        Routes p V site t (length*h + c) (D * η) L ∧
        Routes p V' site t (length*h + c) (D * η) R := by
  let b := c / length
  let A := (1 + exp (C + |b|)) * (C+1)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨6*A, by positivity, ?_⟩
  intro S K X _ v na k p _ _ site h η hn hx
  have hb : vol X + exp (C + |b|) * vol X ≤ A * (1 + |h|) := by
    rw [← one_add_mul]
    unfold A
    rw [mul_assoc _ (C+1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hx, mul_nonneg hc (abs_nonneg h)]
  have hX : vol X ≤ A * (1 + |h|) :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (vol_nonneg X))) hb
  rcases le_or_gt (vol X * length) (length*h+c) with he|he
  · exact ⟨Unit, inferInstance, inferInstance, _,0, add_zero _,
      routes_id p ht (.inl ⟨rfl,he⟩) hn ha hX, routes_zero p _ _ _ _ _⟩
  rcases le_or_gt (vol X * length) (-(length*h+c)) with he'|he'
  · exact ⟨Unit, inferInstance, inferInstance, 0,_, zero_add _, routes_zero p _ _ _ _ _,
      routes_id p ht (.inr ⟨rfl,he'⟩) hn ha hX⟩
  have hpos : 0 < length :=
    hl.lt_of_ne (by intro h0; rw [← h0] at he he'; linarith only [he,he'])
  have heq : (h+b)*length = length*h+c := by
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', mul_comm h]
  rw [← heq] at he he' ⊢
  rw [← neg_mul] at he'
  have hs := lt_of_mul_lt_mul_right he hl
  have hs' := lt_of_mul_lt_mul_right he' hl
  obtain ⟨Y,I,J,_,_,_,_,_,_,f,g,hy,hi,hj,he⟩ := slant v (max_lt hs hs')
  have hfee : vol X + vol Y ≤ A * (1 + |h|) := by
    refine le_trans (add_le_add le_rfl (le_trans hy (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr ?_) (vol_nonneg _)))) hb
    have ht : |h| ≤ |h+b| + |b| := by simpa using abs_add_le (h+b) (-b)
    linarith only [hx,ht]
  have hY : vol Y ≤ A * (1 + |h|) :=
    le_trans (le_add_of_nonneg_left (vol_nonneg _)) hfee
  refine ⟨Y, inferInstance, inferInstance, _,_, he, ?_, ?_⟩
  · apply by_charge p ht (r:=vol I) (.inl ⟨rfl,rfl,?_⟩) hn ha hX hY
      (vol_nonneg _) (by linarith only [hi,hfee,hs]) (fun x y => estimate p f ..)
    apply mul_le_mul_of_nonneg_right _ hl
    linarith only [hi]
  · apply by_charge p ht (r:=vol J) (.inr ⟨rfl,rfl,?_⟩) hn ha hX hY
      (vol_nonneg _) (by linarith only [hj,hfee,hs']) (fun x y => estimate_flip p g ..)
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ hl
    linarith only [hj]

end OAI.NumberTheory.RankCircuits.Geo
end
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Controls -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Upper profiles controlling a central price

Splicing and splitting as in OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing
and OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.
-/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
open scoped Classical

variable {J S K : Type}
  [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

lemma leg_vol_le {A X : Type} [Finite A] [Nonempty A] [Finite X]
    (M : Layout S A) (s : S) (g : A → X)
    (h : ∀ a b, g a = g b → M.rel s a b) :
    vol (M.Leg s) ≤ vol X := by
  apply log_le_log (by exact_mod_cast Nat.card_pos)
  norm_cast
  refine Nat.card_le_card_of_injective (fun x => g x.out) ?_
  intro x y e
  simpa only [M.coord_out] using (M.coord_eq_iff ..).mpr (h _ _ e)

def place (site : J → Knot → S) (z : Grid J) : J → S := fun j => site j (z j)

def sched (site : J → Knot → S) (z : Grid J) : J ⊕ S → S := Sum.elim (place site z) id

def Controls (p : QPrice S v na k) (site : J → Knot → S)
    (cap : J → ℝ) (F : Grid J → ℝ) (B : ℝ) : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A] (M' : Layout (J ⊕ S) A),
    (∀ j, vol (M'.Leg (.inl j)) ≤ cap j) → ∀ (T : A → K) (r : ℝ),
    (∀ z, p.val (M'.map (sched site z)) T ≤ ↑(r + F z)) →
    p.val (M'.map (sched site (fun _ => M))) T ≤ ↑(r+B)

variable {p : QPrice S v na k} {site : J → Knot → S}
variable {cap : J → ℝ} {F : Grid J → ℝ} {B : ℝ}

lemma Controls.mono {B' : ℝ} (h : Controls p site cap F B) (le : B ≤ B') :
    Controls p site cap F B' := by
  intro A _ _ N hN T r hT
  exact (h N hN T r hT).trans (WithBot.coe_le_coe.mpr (by gcongr))

private lemma focus (j : J)
    (h : ∀ {X I : Type} [Fintype X] [Nonempty X] [Finite I] [Nonempty I]
      (N : Layout (J ⊕ S) I) (_ : Sum.inl j ∉ N.supp),
      let M' := (Layout.atom (.inl j) X).prod N
      vol X ≤ cap j →
      (∀ l, vol (M'.Leg (.inl l)) ≤ cap l) →
      ∀ (T : X × I → K) (r : ℝ),
      (∀ z, p.val (M'.map (sched site z)) T ≤ ↑(r + F z)) →
      p.val (M'.map (sched site (fun _ => M))) T ≤ ↑(r+B)) :
    Controls p site cap F B := by
  intro A _ _ M' hM T r hT
  obtain ⟨X,I,_,_,_,N,e,hcard,hj,rfl⟩ := M'.exists_split (.inl j)
  have : Nonempty I := ⟨(e Classical.ofNonempty).2⟩
  let := Fintype.ofFinite X
  simp_rw [Layout.map_comap] at hT ⊢
  rw [show T = (T ∘ e.symm) ∘ e by ext; simp] at hT ⊢
  simp_rw [p.val_comap] at hT ⊢
  refine h N hj ?_ ?_ _ _ hT
  · simpa only [vol,hcard] using hM j
  · intro l
    let N' := (Layout.atom (.inl j) X).prod N
    refine le_trans (leg_vol_le _ _ ((N'.comap e).coord (.inl l) ∘ e.symm) ?_) (hM l)
    intro x y he
    have a := ((N'.comap e).coord_eq_iff _ _ _).mp he
    change N'.rel _ (e _) (e _) at a
    simpa only [Equiv.apply_symm_apply] using a

private lemma sched_update {I : Type} (N : Layout (J ⊕ S) I)
    (j : J) (hj : Sum.inl j ∉ N.supp) (z : Grid J) (q : Knot) :
    N.map (sched site (Function.update z j q)) = N.map (sched site z) := by
  apply N.map_congr
  rintro (l|s) hs
  · change site l _ = site l (z l)
    have ne : l ≠ j := by rintro rfl; contradiction
    rw [Function.update_of_ne ne]
  · rfl

private abbrev child {A : Type} (M' : Layout (J ⊕ S) A) (site : J → Knot → S) (j : J) (Y : Type) :=
  M'.prod (Layout.wire (.inr (site j R)) (.inr (site j L)) Y)

private lemma child_val {A : Type} (N : Layout (J ⊕ S) A)
    (j : J) (z : Grid J) (Y : Type) :
    (child N site j Y).map (sched site z) =
      (N.map (sched site z)).prod (Layout.wire (site j R) (site j L) Y) := by
  simp only [child, Layout.wire, Layout.map_prod, Layout.map_atom]
  rfl

private lemma on_branch (j : J) {t s e : ℝ} {q : Knot}
    (hq : Controls p site cap (shave t F j s q) B)
    {X Y I : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Finite I] [Nonempty I]
    (N : Layout (J ⊕ S) I) (hj : Sum.inl j ∉ N.supp)
    (T : X × I → K) (r : ℝ)
    (V : Quad X Y → K) (hV : Routes p V (site j) t s e q) :
    let N' := (Layout.atom (.inl j) X).prod N
    (∀ l, vol (N'.Leg (.inl l)) ≤ cap l) →
    (∀ z, p.val (N'.map (sched site z)) T ≤ ↑(r + F z)) →
    p.val ((child N' site j Y).map (sched site (fun _ => M))) (join T V) ≤
      ↑(r + e + p.dist (site j R) (site j L) * vol Y + B) := by
  intro N' hN hT
  refine hq _ ?_ _ _ ?_
  · intro l
    refine le_trans (leg_vol_le _ _ (N'.coord (.inl l) ∘ Prod.fst) ?_) (hN l)
    intro x y he
    exact ⟨(N'.coord_eq_iff ..).mp he, by simp [Layout.wire]⟩
  · intro z
    rw [child_val]
    have split (z) : N'.map (sched site z) =
        (Layout.atom (site j (z j)) X).prod (N.map (sched site z)) := by
      rw [show N' = (Layout.atom (.inl j) X).prod N from rfl, Layout.map_prod, Layout.map_atom]
      rfl
    simp_rw [split] at hT ⊢
    unfold shave
    rcases min_choice (F z) (F (Function.update z j q) + (coord t (z j) - coord t q) * s) with hl|hr
    · rw [hl]
      refine (val_join p _ T V _ _ _ _).trans ((add_le_add (hT z) (hV _ _ (.inl rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)
    · rw [hr]
      have hl := hT (Function.update z j q)
      rw [sched_update N j hj, Function.update_self] at hl
      refine (val_join p _ T V _ _ _ _).trans ((add_le_add hl (hV _ _ (.inr rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)

variable [Fintype S]

def toll (p : QPrice S v na k) := p.width Finset.univ * log 2

lemma toll_nonneg (p : QPrice S v na k) : 0 ≤ toll p :=
  mul_nonneg (p.width_nonneg _) (log_nonneg (by norm_num))

lemma Controls.split {t s e : ℝ} {j : J}
    (hL : Controls p site cap (shave t F j s L) B)
    (hR : Controls p site cap (shave t F j s R) B)
    (h : ∀ {X : Type} [Fintype X] [Nonempty X], vol X ≤ cap j →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
        V + V' = tmul (wire X K) (wire Y K) ∧
        Routes p V (site j) t s e L ∧ Routes p V' (site j) t s e R) :
    Controls p site cap F (B + e + toll p) := by
  have : Nonempty S := ⟨site j M⟩
  apply focus j
  intro X I _ _ _ _ N hj N' hx hN T r hT
  obtain ⟨Y,_,_,V,V',he,hv,hv'⟩ := h hx
  have both := max_le (on_branch j hL N hj T r V hv hN hT)
    (on_branch j hR N hj T r V' hv' hN hT)
  have u := le_trans (p.val_add_le Finset.univ_nonempty (by simp) _ _) (add_le_add both le_rfl)
  rw [join_add T he, child_val, p.val_tmul, p.val_wire, ← WithBot.coe_add] at u

  refine WithBot.le_of_add_le_add_right (by simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true]) (u.trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  unfold toll vol
  exact le_of_eq (by ring)

end OAI.NumberTheory.RankCircuits.Geo
end
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Landscape -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Landscape interpolation near nominal segments

A form allowing first-order log-size growth. Used both for metric geometry
and for asymptotic archimedean Config prices.
-/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
open scoped Classical

variable {J : Type} {t : ℝ} {length h : J → ℝ}

def Drift (t : ℝ) (length h : J → ℝ) (bias : Grid J → ℝ) : Prop :=
  ∀ z j i, bias z = bias (Function.update z j i) +
    (coord t (z j) - coord t i) * (length j * h j)

lemma Drift.zero (t : ℝ) (length : J → ℝ) : Drift t length 0 0 := by
  simp [Drift]

private lemma Drift.shave_eq {bias : Grid J → ℝ} (hb : Drift t length h bias)
    {m : ℝ} (hm : 0 ≤ m) (f : Grid J → ℝ) (j : J) (c : ℝ) (i : Knot) :
    shave t (fun z => m * (bias z + f z)) j (length j * (m*h j) + m*c) i =
      fun z => m * (bias z + shave t f j c i z) := by
  funext z
  unfold shave
  rw [← min_add_add_left, mul_min_of_nonneg _ _ hm]
  congr 1
  rw [hb z j i]
  ring

private def Proof (t : ℝ) (length : J → ℝ) (b : ℝ) (f : Grid J → ℝ) : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ m : ℝ, 1 ≤ m → ∀ C : ℝ, 0 ≤ C →
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {S K : Type} [Fintype S] [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
        (p : QPrice S v na k) (site : J → Knot → S)
        (η : ℝ) (h : J → ℝ) (bias : Grid J → ℝ), 0 ≤ η →
        (∀ j, Near p.dist (site j) t (length j) (h j) η) →
        Drift t length h bias →
        Controls p site (fun j => m * (C + |h j|))
          (fun z => m * (bias z + f z))
          (m * (bias (fun _ => M) + b) + N * toll p + D * η)

private lemma near_mul {S : Type} {d : S → S → ℝ} {site : Knot → S}
    {ℓ x η m : ℝ} (hn : Near d site t ℓ x η) (hm : 1 ≤ m) :
    Near d site t ℓ (m*x) (m*η) := by
  intro i j
  have m0 := zero_le_one.trans hm
  rw [abs_mul m,abs_of_nonneg m0]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hn i j) m0)
  rw [mul_left_comm m, mul_add m, mul_one]
  gcongr

variable {b : ℝ} {f : Grid J → ℝ}

private lemma proof_start (hf : f (fun _ => M) < b) : Proof t length b f := by
  refine ⟨0, le_rfl, fun m hm _ _ => ⟨0, le_rfl, ?_⟩⟩
  intro S K _ _ v na k p site η h bias _ _ _ A _ _ N _ T r hT
  refine (hT _).trans (WithBot.coe_le_coe.mpr ?_)
  simp only [zero_mul, add_zero]
  have := zero_le_one.trans hm
  gcongr

private lemma proof_step (ht : t ∈ Set.Icc 0 1) (hl : ∀ j, 0 ≤ length j)
    {j : J} {c : ℝ}
    (hL : Proof t length b (shave t f j c L))
    (hR : Proof t length b (shave t f j c R)) :
    Proof t length b f := by
  obtain ⟨NL,nL,hL⟩ := hL
  obtain ⟨NR,nR,hR⟩ := hR
  refine ⟨max NL NR + 1, by positivity, ?_⟩
  intro m hm C hc
  obtain ⟨DL,dL,hL⟩ := hL m hm C hc
  obtain ⟨DR,dR,hR⟩ := hR m hm C hc
  have m0 := zero_le_one.trans hm
  obtain ⟨D,dd,hd⟩ := splice ht (hl j) (mul_nonneg m0 hc) (m*c)
  refine ⟨max DL DR + D*m, by positivity, ?_⟩
  intro S K _ _ v na k p site η h bias hη hn hb
  have toll0 := toll_nonneg p
  rw [show m * (bias (fun _ => M) + b) + (max NL NR + 1) * toll p +
          (max DL DR + D*m) * η =
        (m * (bias (fun _ => M) + b) + max NL NR * toll p + max DL DR * η)
          + D * (m*η) + toll p by ring]
  apply Controls.split (t:=t) (s:=length j * (m*h j) + m*c) (j:=j)
  · rw [hb.shave_eq m0]
    exact Controls.mono (hL p site η h bias hη hn hb) (by gcongr <;> exact le_max_left ..)
  · rw [hb.shave_eq m0]
    exact Controls.mono (hR p site η h bias hη hn hb) (by gcongr <;> exact le_max_right ..)
  · intro X _ _ hx
    exact hd p (near_mul (hn j) hm)
      (by rwa [abs_mul, abs_of_nonneg m0, ← mul_add])

private lemma lift_vol {S X : Type} [Finite X] [Nonempty X] (N : Layout J X) (j : J) (n : ℕ) :
    vol (((N.pow n).map (Sum.inl : J → J ⊕ S)).Leg (.inl j)) ≤ n * vol (N.Leg j) := by
  refine le_trans (leg_vol_le _ _ (fun x i => N.coord j (x i)) ?_) ?_
  · intro x y e l el
    have : l = j := Sum.inl.inj el
    subst l
    exact fun i => (N.coord_eq_iff ..).mp (congrFun e i)
  · simp [vol, Nat.card_fun, log_pow]

section power
variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k) (site : J → Knot → S)
  [Finite X] [Nonempty X]

private lemma lift_amplify {n : ℕ} (hn : 0 < n) {cap : J → ℝ}
    (hh : Controls p site (fun j => n * cap j) (fun z => n * f z) (n * b))
    (N : Layout J X) (T : X → K)
    (hcap : ∀ j, vol (N.Leg j) ≤ cap j)
    (hf : ∀ z, p.val (N.map (place site z)) T ≤ ↑(f z)) :
    p.val (N.map (place site (fun _ => M))) T ≤ ↑b := by
  have e (z) : (((N.pow n).map Sum.inl).map (sched site z)) =
      (N.map (place site z)).pow n := by
    rw [← Layout.map_comp, Layout.pow, Layout.map_pi]
    rfl
  have aux := hh ((N.pow n).map Sum.inl)
    (fun j => (lift_vol N j n).trans (mul_le_mul_of_nonneg_left (hcap j) (by positivity)))
    (tpow T n) 0 (by
      intro z
      dsimp only
      rw [e, p.val_tpow, zero_add, ← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (hf z) n)
  rw [e, p.val_tpow, zero_add] at aux
  revert aux
  generalize p.val _ T = x
  induction x
  · exact fun _ => bot_le
  rw [← WithBot.coe_nsmul, nsmul_eq_mul, WithBot.coe_le_coe, WithBot.coe_le_coe]
  exact fun h => le_of_mul_le_mul_right (by rwa [mul_comm _ (n:ℝ), mul_comm b]) (by positivity)

end power

/-- Joint interpolation, with compensation for drift terms.

* A fixed-length knot interval per leg; we need sites for the left/right
  endpoints and t-interpolant.
* QPrice wire distances differ slightly from exact within-interval
  distances. On each interval this error times (1+|slope|) is small.
* Cap log leg sizes at |slope| + C.
* Subtract the drift (slope times interval coordinate, summed over
  intervals), and arbitrary constant offset.

If these adjusted prices are bounded above by the input profile
on all grid placements, then actual central adjusted price
is bounded above by the interpolation of its diagonal endpoint
bounds, plus ε. (Here fused into a strict target b.)
-/
lemma landscape [Fintype J] (ht : t ∈ Set.Ioo 0 1) (hl : ∀ j, 0 ≤ length j)
    (hf : (1-t) * f (fun _ => L) + t * f (fun _ => R) < b) {C : ℝ} (hc : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {S K X : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
      (p : QPrice S v na k) (site : J → Knot → S) (a : S),
    p.dist a a ≤ C → (∀ j i, p.dist a (site j i) ≤ C) →
    ∀ (h : J → ℝ), (∀ j, Near p.dist (site j) t (length j) (h j) η) →
    ∀ (bias : Grid J → ℝ), Drift t length h bias →
    ∀ [Finite X] [Nonempty X] (N : Layout J X) (T : X → K),
      (∀ j, vol (N.Leg j) ≤ C + |h j|) →
      (∀ z, p.val (N.map (place site z)) T ≤ ↑(bias z + f z)) →
      p.val (N.map (place site (fun _ => M))) T ≤ ↑(bias (fun _ => M) + b) := by
  obtain ⟨b',hf',hb'⟩ := exists_between hf
  obtain ⟨A,hA,hP⟩ := bootstrap ht (Proof t length b')
    (fun _ => proof_start)
    (fun _ _ _ => proof_step ⟨ht.1.le,ht.2.le⟩ hl)
    f hf'
  let S' := Option (J × Knot)
  let T₀ := (C + ∑ _ : S', C) * log 2
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((A*T₀ + 1) / (b-b')))
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr hb')] at hn
  have hn' : 0 < n := by exact_mod_cast hn.1
  obtain ⟨D,hD,hB⟩ := hP n (by exact_mod_cast hn') C hc
  obtain ⟨η,hη,hD'⟩ : ∃ η : ℝ, 0 < η ∧ D*η ≤ 1 :=
    ⟨1/(D+1), by positivity, by rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]; linarith⟩
  refine ⟨η,hη, ?_⟩
  intro S K X _ v na k p site a ha hsite h hnear bias hb _ _ N T hcap hp
  let g : S' → S := fun x => Option.elim x a (fun z => site z.1 z.2)
  let q := p.pull g
  let site' (j : J) (i : Knot) : S' := some (j,i)
  have htoll : toll q ≤ T₀ := by
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
    have hd (x) : q.dist none x ≤ C := by
      rw [show q = p.pull g from rfl, QPrice.pull_dist]
      cases x
      · exact ha
      · exact hsite _ _
    exact (q.width_le_star none _).trans (add_le_add (hd _) (Finset.sum_le_sum (fun _ _ => hd _)))
  have eq (z) : p.val (N.map (place site z)) T = q.val (N.map (place site' z)) T := by
    unfold q; rw [QPrice.pull_val, ← Layout.map_comp]; rfl
  simp_rw [eq] at hp ⊢
  refine lift_amplify q site' hn' ?_ N T hcap hp
  refine Controls.mono (hB q site' η h bias hη.le ?_ hb) ?_
  · intro j i l
    rw [show q = p.pull g from rfl, QPrice.pull_dist]
    exact hnear j i l
  · linarith only [hn.2,hD',mul_le_mul_of_nonneg_left htoll hA]

end OAI.NumberTheory.RankCircuits.Geo
end
end
end

/- OAI_NumberTheory_RankCircuits_PriceGeometry_Assembly -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot Set WireGeometry
open scoped Classical

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
variable {d : Distance S}

def raw (S : Type) : Set (Distance S) :=
  {d | ∃ (K : Type) (_ : Field K) (v : AbsoluteValue K ℝ) (W : Finset S → ℝ)
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v), p.d = d}

lemma mem_raw (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) : p.d ∈ raw S := ⟨K,inferInstance,v,W,p,rfl⟩

lemma d_eq (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W v) : (QPrice.ofUnitPrice p).dist = p.d := by
  funext x y
  exact QPrice.ofPrice_width _ _ _ (by simp)


lemma eval_tendsto {ι : Type*} {l : Filter ι} {g : ι → Distance S}
    (hg : Tendsto g l (𝓝 d)) (x y : S) :
    Tendsto (fun i => g i x y) l (𝓝 (d x y)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg x) y

lemma tendsto_d (d : Distance S) (x y : S) :
    Tendsto (fun e => e x y) (𝓝[raw S] d) (𝓝 (d x y)) :=
  eval_tendsto (tendsto_id'.mpr nhdsWithin_le_nhds) _ _

lemma raw_pseudo (he : d ∈ raw S) : IsPseudo d := by
  obtain ⟨_,_,_,_,p,rfl⟩ := he
  exact p.isPseudo

lemma pseudo (hd : d ∈ closure (raw S)) : IsPseudo d := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hd
  have ev : ∀ᶠ e in 𝓝[raw S] d, IsPseudo e :=
    mem_of_superset self_mem_nhdsWithin fun _ => raw_pseudo
  exact ⟨fun x => tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x x)
    tendsto_const_nhds (ev.mono (fun _ h => h.self x)),
    fun x y => tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x y)
      (tendsto_d d y x) (ev.mono (fun _ h => h.comm x y)),
    fun x y z => le_of_tendsto_of_tendsto (tendsto_d d x z)
      ((tendsto_d d x y).add (tendsto_d d y z)) (ev.mono (fun _ h => h.triangle ..))⟩

def kd (site : Bool → Knot → S) (d : Distance S) (z : Grid Bool) :=
  d (site false (z false)) (site true (z true)) * log 2

lemma kd_tendsto (site : Bool → Knot → S) (d : Distance S) (z : Grid Bool) :
    Tendsto (fun e => kd site e z) (𝓝[raw S] d) (𝓝 (kd site d z)) :=
  (tendsto_d d _ _).mul_const _

lemma knot_convex (hd : d ∈ closure (raw S))
    (site : Bool → Knot → S) (length : Bool → ℝ) (hl : ∀ j, 0 ≤ length j)
    {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hs : ∀ j i k, d (site j i) (site j k) = |coord t i - coord t k| * length j) :
    kd site d (fun _ => M) ≤
    (1-t)*kd site d (fun _ => L) + t*kd site d (fun _ => R) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hd
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let f (z) := kd site d z + ε/2
  let b := (1-t)*kd site d (fun _ => L) + t*kd site d (fun _ => R) + ε
  have hf : (1-t)*f (fun _ => L) + t*f (fun _ => R) < b := by
    dsimp only [f, b]; linarith only [hε]
  let N := Layout.wire false true (Fin 2)
  let a := site false L
  obtain ⟨c,hc⟩ := (finite_range (fun jk : Bool × Knot =>
    max (vol (N.Leg jk.1)) (d a (site jk.1 jk.2)))).bddAbove
  obtain ⟨C,h0,hC⟩ := (exists_gt (max 0 c)).imp (fun _ h => max_lt_iff.mp h)
  have hb (j k) : vol (N.Leg j) < C ∧ d a (site j k) < C :=
    max_lt_iff.mp (lt_of_le_of_lt (hc ⟨(j,k),rfl⟩) hC)
  obtain ⟨η,hη,h⟩ := landscape ht hl hf h0.le
  have h₁ : ∀ᶠ e in 𝓝[raw S] d, ∀ j k, e a (site j k) ≤ C :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (tendsto_d d ..).eventually (ge_mem_nhds (hb j k).2)
  have h₂ : ∀ᶠ e in 𝓝[raw S] d, ∀ z, kd site e z ≤ f z :=
    eventually_all.mpr fun z => (kd_tendsto site d z).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  have h₃ : ∀ᶠ e in 𝓝[raw S] d, ∀ j, Near e (site j) t (length j) 0 η := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    refine (((tendsto_d d (site j i) (site j k)).sub_const _).abs.mul_const _).eventually
      (ge_mem_nhds ?_)
    simpa [hs]
  apply le_of_tendsto (kd_tendsto site d _)
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃] with e he he₁ he₂ he₃
  obtain ⟨K,_,v,W,P,rfl⟩ := he
  let p := QPrice.ofUnitPrice P
  have eq (z) : p.val (N.map (place site z)) (wire _ K) = ↑(kd site P.d z) := by
    simp only [N, Layout.wire, Layout.map_prod, Layout.map_atom]
    rw [p.val_wire]
    simp [place,p,d_eq,kd]
  have fin := h p site a
    (by rw [d_eq]; exact he₁ false L) (by rwa [d_eq]) 0 (by rwa [d_eq])
    0 (Drift.zero _ _) N (wire _ K)
    (fun j => by simpa using (hb j L).1.le)
    (fun z => by simpa only [eq,WithBot.coe_le_coe,Pi.zero_apply,zero_add] using he₂ z)
  simpa only [eq,WithBot.coe_le_coe,Pi.zero_apply,zero_add] using fin

lemma convex (hd : d ∈ closure (raw S)) (x y z X Y Z : S) (t : ℝ) (ht : t ∈ Icc 0 1)
    (hx : Between d x y z t) (hX : Between d X Y Z t) :
    d z Z ≤ (1-t)*d x X + t*d y Y := by
  have hp := pseudo hd
  rcases ht.1.eq_or_lt with rfl|ht₀
  · linarith only [hp.triangle z x Z, hp.triangle x X Z, hx.1,hX.1,hp.comm z x]
  rcases ht.2.eq_or_lt with rfl|ht₁
  · linarith only [hp.triangle z y Z, hp.triangle y Y Z, hx.2,hX.2,hp.comm Y Z]
  let site : Bool → Knot → S
    | false, L => x | false, R => y | false, M => z
    | true, L => X | true, R => Y | true, M => Z
  have hs (j) : Between d (site j L) (site j R) (site j M) t := by
    cases j
    · exact hx
    · exact hX
  let len (j) := d (site j L) (site j R)
  have hl (j) : 0 ≤ len j := by
    let := hp.space
    exact dist_nonneg (x:=site j L)
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
  rw [add_mul,mul_assoc,mul_assoc t]
  refine knot_convex hd site len hl ⟨ht₀,ht₁⟩ ?_
  intro j i k
  unfold len
  cases i <;> cases k
  all_goals simp only [coord, sub_zero, zero_sub, sub_self, abs_neg, abs_one, abs_zero,
    zero_mul, one_mul, hp.self, abs_of_pos ht₀, abs_of_pos (sub_pos.mpr ht₁)]
  · exact (hs j).1
  · exact hp.comm ..
  · rw [hp.comm, (hs j).2]
  · rw [hp.comm, (hs j).1]
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht₁), (hs j).2]

lemma laws (hd : d ∈ closure (raw S)) : WireLaws d where
  toIsPseudo := pseudo hd
  convex := convex hd
  crossing x y z w t u δ ht hu hl hr a b a' b' := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hd
    have conv (z w a b : S) (r : ℝ) :
        Tendsto (fun e => charge e x y z w a b t u r) (𝓝[raw S] d)
          (𝓝 (charge d x y z w a b t u r)) :=
      ((((tendsto_d d ..).add (tendsto_d d ..)).const_mul _).add
        (((tendsto_d d ..).add (tendsto_d d ..)).const_mul _)).add
          ((tendsto_d d ..).const_mul _)
    apply le_of_tendsto_of_tendsto
      (((tendsto_d d ..).const_mul _).add ((tendsto_d d ..).const_mul _))
      ((conv ..).max (conv ..))
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨_,_,_,_,p,rfl⟩ := he
    rw [← d_eq]
    exact crossing _ (fun _ => p.ultra.apply_intCast_le_one (by simp) (map_one _) (by intro x; simp))
      x y z w t u δ ht hu hl hr a b a' b'

lemma insert_raw (hd : d ∈ raw S) (a b : S) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ e ∈ raw (Option S), e.pull some = d ∧ Between e (some a) (some b) none t := by
  obtain ⟨_,_,_,_,p,rfl⟩ := hd
  obtain ⟨_,q,hq,be⟩ :=
    p.insert_many (fun _ : Unit => a) (fun _ => b) (fun _ => t) (fun _ => ht)
  refine ⟨_, mem_raw (q.pull (fun x => x.elim (.inr ()) Sum.inl)), ?_, ?_⟩
  · funext x y
    unfold Distance.pull
    rw [q.pull_d]
    exact hq.d x y
  · simp only [Between, q.pull_d]
    exact be ()

lemma insert_cl (hd : d ∈ closure (raw S)) (a b : S) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ e ∈ closure (raw (Option S)),
      e.pull some = d ∧ Between e (some a) (some b) none t := by
  obtain ⟨u,hu,hd⟩ := mem_closure_iff_ultrafilter.mp hd
  have h : ∀ᶠ e in (u:Filter (Distance S)),
      ∃ g ∈ raw (Option S), g.pull some = e ∧ Between g (some a) (some b) none t :=
    mem_of_superset hu fun _ he => insert_raw he a b t ht
  obtain ⟨g,hg⟩ := h.choice

  have hd' (x y) : Tendsto (fun e => g e (some x) (some y)) u.toFilter (𝓝 (d x y)) :=
    (eval_tendsto (tendsto_id'.mpr hd) x y).congr'
      (hg.mono fun _ h => congrFun (congrFun h.2.1.symm x) y)
  have ha (x : Option S) :
      ∃ r, Tendsto (fun e => g e (some a) x) u.toFilter (𝓝 r) := by
    cases x with
    | some x => exact ⟨_,hd' a x⟩
    | none =>
      exact ⟨_, ((hd' a b).const_mul t).congr' (hg.mono fun _ h => h.2.2.1.symm)⟩
  have lim (x y) : ∃ r, Tendsto (fun e => g e x y) u.toFilter (𝓝 r) := by
    obtain ⟨rx,hx⟩ := ha x
    obtain ⟨ry,hy⟩ := ha y
    obtain ⟨C,hC⟩ := exists_gt (rx+ry)
    let f (e) := g e x y
    have hb : ∀ᶠ e in u.toFilter, f e ∈ Icc 0 C := by
      filter_upwards [hg, (hx.add hy).eventually (ge_mem_nhds hC)] with e he hb
      have hp := raw_pseudo he.1
      let := hp.space
      exact ⟨dist_nonneg (x:=x) (y:=y), (hp.triangle x (some a) y).trans (by rwa [hp.comm x])⟩
    obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f)
      (le_principal_iff.mpr (show Icc 0 C ∈ u.map f from hb))
    exact ⟨r, hr⟩
  choose D hD using lim
  have hlim := tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (hD x)
  exact ⟨D, isClosed_closure.mem_of_tendsto hlim (hg.mono fun _ h => subset_closure h.1),
    funext fun x => funext fun y => tendsto_nhds_unique (hD _ _) (hd' x y),
    tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
      (hg.mono fun _ h => h.2.2.1),
    tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
      (hg.mono fun _ h => h.2.2.2)⟩

def family : Family where
  good d := d ∈ closure (raw _)
  closed _ := isClosed_closure
  pull {I J} _ _ _ _ _ hd f := by
    refine MapsTo.closure (s:=raw J) (t:=raw I) (f:=fun e => e.pull f) ?_ ?_ hd
    · rintro _ ⟨K,_,v,W,p,rfl⟩
      exact ⟨K,inferInstance,v,_,p.pull f,funext fun _ => funext fun _ => p.pull_d ..⟩
    · unfold Distance.pull; fun_prop
  smul {I} _ _ _ hd s hs := by
    refine MapsTo.closure (s:=raw I) (t:=raw I) (f:=(s • ·)) ?_ ?_ hd
    · rintro _ ⟨K,_,v,W,p,rfl⟩
      obtain ⟨v',h⟩ := p.exists_powAV hs
      exact ⟨K,inferInstance,v',_,p.scalePow hs h,rfl⟩
    · fun_prop
  insert hd := insert_cl hd
  laws hd := laws hd

theorem geometry : OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry where
  laws p := laws (subset_closure (mem_raw p))
  cat {S} _ _ _ _ p t ht a b m h z := by
    let f : Fin 4 → S := ![a,b,m,z]
    have hd : family.good ((p.pull f).d) := subset_closure (mem_raw (p.pull f))
    have he : Between ((p.pull f).d) 0 1 2 t := by
      simp only [Between,p.pull_d]
      exact h
    have := family.cat hd ht he 3
    simp only [p.pull_d] at this
    exact this
  insert_many p := p.insert_many

end OAI.NumberTheory.RankCircuits.Geo
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Formula -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Momentum MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

section Real

open Set Real


private lemma kernel_integrable :
    IntegrableOn (fun x => -log (1 - exp (-x))) (Ioi 0) := by
  have pos {x : ℝ} (hx : 0 < x) : 0 < 1 - exp (-x) := by simpa
  have nn {x : ℝ} (hx : 0 < x) : 0 ≤ -log (1 - exp (-x)) :=
    neg_nonneg.mpr (log_nonpos (pos hx).le (sub_le_self _ (exp_pos _).le))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun x => x - log x) (Ioc 0 1) :=
      ((continuous_id.intervalIntegrable _ _).sub intervalIntegral.intervalIntegrable_log').1
    refine hi.integrable.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (nn hx.1)]
    have hl : x * exp (-x) ≤ 1 - exp (-x) := by
      have hv := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
      rw [← exp_add,add_neg_cancel,exp_zero] at hv
      linarith
    have h := log_le_log (mul_pos hx.1 (exp_pos _)) hl
    rw [log_mul hx.1.ne' (exp_pos _).ne', log_exp] at h
    linarith
  · refine ((integrableOn_exp_neg_Ioi 1).integrable.const_mul 2).mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have h0 := zero_lt_one.trans hx

    rw [Real.norm_of_nonneg (nn h0)]
    have h2 : 2 * exp (-x) ≤ 1 := by
      rw [exp_neg,← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by linarith [add_one_le_exp x]) (exp_pos _).le
    have h3 : (1 - exp (-x))⁻¹ ≤ 1 + 2*exp (-x) := by
      rw [← one_div]
      exact (div_le_iff₀ (pos h0)).mpr (by nlinarith [exp_pos (-x)])
    linarith [one_sub_inv_le_log_of_pos (pos h0)]

end Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} {K S : Type} [Field K]

theorem Heat.formula (L : Heat ι E K S) {r F} (hf : Good r F) :
    Integrable (gain r F) (ν E L.T) ∧
      L.U r F = (∫ k, gain r F k ∂ν E L.T) := by
  have := Geo.geometry
  obtain ⟨μ,hμ,h0,hi,hg,hh⟩ := L.represent hf
  suffices e : μ = ν E L.T by rw [← e]; exact ⟨hi,hg.symm⟩
  have h : Hinge.Transform μ (fun x a => L.rate ⟨x,-a⟩) := ⟨h0,hh⟩
  have dd (a b c : ℝ) : a / b / c = a / (b*c) := by ring
  apply h.unique

  · refine ⟨?_,fun x a ha => ⟨integrable_hinge_ν x ha L.pos,?_⟩⟩
    · have hν : ν E L.T {0} = 0 := le_antisymm
        ((ν_le_Λ _ _ _).trans_eq (Λ_singleton_zero _)) bot_le
      simpa [ae_iff,Set.ofPred_eq_eq_singleton] using hν
    · rw [integral_hinge_ν x ha L.pos]
      simp [Heat.rate, hingeCost,neg_div,dd]
  · intro x
    by_cases hx : x = 0
    · simp [Heat.rate,hingeCost,hx]
    have hj := (integrableOn_Ioi_comp_mul_left_iff
      (fun y => -Real.log (1-Real.exp (-y))) 0
      (inv_pos.mpr (mul_pos L.pos (norm_pos_iff.mpr hx)))).mpr (by
        rw [mul_zero]; exact kernel_integrable)
    simpa only [Heat.rate,hingeCost,neg_neg,neg_div,dd,inv_mul_eq_div,IntegrableOn]
      using hj.integrable.const_mul ‖x‖

/-- Temperatures tending to a fixed positive value. -/
theorem Air.formula (A : Air ι E K S) {t : ι → ℝ} {T : ℝ}
    (hp : 0 < T) (ht : Tendsto t A.u (𝓝 T)) {r F} (hf : Good r F) :
    Integrable (gain r F) (ν E T) ∧
      Tendsto (fun i => thermal (A.price i) (A.site i) (t i) r F) A.u
        (𝓝 (∫ k, gain r F k ∂ν E T)) :=
  let L : Heat ι E K S := ⟨A,t,T,hp,ht⟩
  ⟨(L.formula hf).1, (L.formula hf).2 ▸ L.tendsto_thermal hf⟩

def Air.const {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (σ : E → S)
    (h : ∀ x y, p.d (σ x) (σ y) = dist x y) :
    Air Unit E K S where
  u := pure ()
  site := fun _ => σ
  av := fun _ => v
  width := fun _ => W
  price := fun _ => p
  metric := fun x y => by simpa only [h] using tendsto_const_nhds


/-- Web price formula on any Euclidean slice of a wire price. -/
theorem thermal_formula {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (σ : E → S)
    (h : ∀ x y, p.d (σ x) (σ y) = dist x y)
    {r F} (hf : Good r F) {T} (hp : 0 < T) :
    Integrable (gain r F) (ν E T) ∧
      thermal p σ T r F = ∫ k, gain r F k ∂ν E T :=
  let ⟨hi,ht⟩ := (Air.const p σ h).formula hp tendsto_const_nhds hf
  ⟨hi,tendsto_nhds_unique tendsto_const_nhds ht⟩

/-- Model value, on Euclidean space at unit temperature. -/
theorem model_formula {W : Finset E → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) (h : ∀ x y, p.d x y = dist x y)
    {r F} (hf : Good r F) :
    model p r F = (↑(∫ k, gain r F k ∂ν E 1) : EReal) := by
  rw [← (thermal_formula p id h hf zero_lt_one).2,
    coe_thermal _ hf _ zero_lt_one]
  have e : billPair (id : E → E) 1 = id := by
    funext p
    simp [billPair]
  rw [e, Finset.image_id]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gain_le_iff (r : Pair E) (F : Finset (Pair E)) (k : E) (s : ℝ) :
    gain r F k ≤ s ↔ 0 ≤ s ∧
      ∀ p ∈ F, ⟪p.site - r.site, k⟫ + p.score - r.score ≤ s := by
  have e (p : Pair E) : linear p k 1 - linear r k 1 =
      ⟪p.site - r.site, k⟫ + p.score - r.score := by
    rw [inner_sub_left,linear,linear]; ring
  simp [gain,excess, Finset.sup'_le_iff,e]

end OAI.NumberTheory.RankCircuits.Bose
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Echo -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Echoes
Asymptotics for differences of thermal costs.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose.Air
open MeasureTheory Momentum Chip Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} {K S : Type} [Field K]

/-- Behavior of a model cost at positive and large temperatures. -/
structure Echo (A : Air ι E K S) (f : ι → ℝ → ℝ) (w : ι → ℝ) (g : E → ℝ) :
    Prop where
  doubles : ∃ c, ∀ i, Doubles (f i) (w i) c
  continuous : Continuous g
  integrable (T : ℝ) : 0 < T → Integrable g (ν E T)
  fixed (t : ι → ℝ) {T : ℝ} : 0 < T → Tendsto t A.u (𝓝 T) →
    Tendsto (fun i => f i (t i)) A.u (𝓝 (∫ k, g k ∂ν E T))

open scoped Classical

variable (A : Air ι E K S)

lemma echo (hd : Doubling S K) {r : Pair E} {F} (h : Good r F) :
    A.Echo (fun i t => thermal (A.price i) (A.site i) t r F)
      (fun i => A.width i ((sites r F).image (A.site i))) (gain r F) where
  doubles :=
    let ⟨c,hc⟩ := hd r F h
    ⟨c,fun _ => hc _ _⟩

  continuous := gain_continuous ..
  integrable _ hp := (A.formula hp tendsto_const_nhds h).1
  fixed _ _ hp ht := (A.formula hp ht h).2

variable {A} {f f' : ι → ℝ → ℝ} {w w' : ι → ℝ} {g g' : E → ℝ}

namespace Echo

omit [BorelSpace E] in
lemma sub (h : A.Echo f w g) (h' : A.Echo f' w' g') :
    A.Echo (f-f') (w-w') (g-g') where
  doubles :=
    let ⟨_,h⟩ := h.doubles
    let ⟨_,h'⟩ := h'.doubles
    ⟨_,fun i => (h i).sub (h' i)⟩
  continuous := h.continuous.sub h'.continuous
  integrable T hp := (h.integrable T hp).sub (h'.integrable T hp)
  fixed t _ hp ht := by
    change Tendsto _ _ (𝓝 (∫ k, g k - g' k ∂ν E _))
    rw [integral_sub (h.integrable _ hp) (h'.integrable _ hp)]
    exact (h.fixed t hp ht).sub (h'.fixed t hp ht)

lemma defect_bound (h : A.Echo f w g) {M} (hb : ∀ k, |g k| ≤ M)
    (T : ℝ) (hp : 0 < T) :
    Integrable g (Λ E) ∧ |(∫ k, g k ∂ν E T) - (∫ k, g k ∂Λ E)| ≤ M/T := by
  have hm := defect_univ_le E T

  have : IsFiniteMeasure (defect E T) := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable g (defect E T) :=
    .of_bound h.continuous.aestronglyMeasurable M (.of_forall hb)
  rw [Λ_eq _ hp, integral_add_measure (h.integrable T hp) hi, sub_add_cancel_left,abs_neg]
  refine ⟨(h.integrable T hp).add_measure hi, ?_⟩
  rw [div_eq_mul_inv]
  refine (norm_integral_le_of_norm_le_const (f:=g) (μ:=defect E T) (.of_forall hb)).trans
    (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hb 0)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal (by positivity))


lemma hot (h : A.Echo f w g) (hb : ∃ M, ∀ k, |g k| ≤ M)
    (hw : ∀ᶠ i in A.u, w i = 0)
    {t : ι → ℝ} (ht : Tendsto t A.u atTop) :
    Integrable g (Λ E) ∧ Tendsto (fun i => f i (t i)) A.u (𝓝 (∫ k, g k ∂Λ E)) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨c,hc⟩ := h.doubles
  refine ⟨(h.defect_bound hM 1 zero_lt_one).1, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨R,hR,hsmall⟩ : ∃ R, 0 < R ∧ (2*c+M)/R < ε/2 :=
    ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
      (half_pos hε))).exists
  have split t (h : R ≤ t) : ∃ s ∈ Set.Icc R (2*R), ∃ n : ℕ, t = 2^n * s := by
    obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ((le_div_iff₀ hR).mpr (by simpa)) one_lt_two
      (x:=t/R)
    rw [pow_succ] at h2
    refine ⟨t/2^n, ⟨?_,?_⟩, n,by field_simp⟩ <;> field_simp at * <;> linarith

  choose! s hs he using fun i (h : R ≤ t i) => split (t i) h
  have hevent := ht.eventually (eventually_ge_atTop R)
  obtain ⟨T,hT,hlim⟩ := (isCompact_Icc (a:=R) (b:=2*R)).ultrafilter_le_nhds
    (A.u.map s) (le_principal_iff.mpr (hevent.mono hs))
  have hp := hR.trans_le hT.1
  have tend := Metric.tendsto_nhds.mp (h.fixed s hp hlim) _ (half_pos hε)
  filter_upwards [tend,hevent,hw] with i hi hti hwi
  obtain ⟨n,en⟩ := he i hti
  have hv := ((hc i).iter n _ (hR.trans_le (hs i hti).1)).trans
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hc i).nonneg) hR (hs i hti).1)
  rw [← en,hwi,zero_mul,sub_zero,← Real.dist_eq] at hv
  have hu := (h.defect_bound hM T hp).2.trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hM 0)) hR hT.1)
  rw [← Real.dist_eq] at hu
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
  rw [add_div] at hsmall
  linarith

end Echo

lemma Echo.pin (h : A.Echo f w g) (hb : ∃ M, ∀ k, |g k| ≤ M)
    {v : ι → ℝ} (c : ℝ)
    (hfv : ∀ T : ℝ, 0 < T → ∀ᶠ i in A.u, |f i T - v i| ≤ c/T) :
    Tendsto v A.u (𝓝 (∫ k, g k ∂Λ E)) := by
  obtain ⟨M,hM⟩ := hb
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨T,hT,hsmall⟩ : ∃ T, 0 < T ∧ (c+M)/T < ε/2 :=
    ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
      (half_pos hε))).exists
  have tend := Metric.tendsto_nhds.mp (h.fixed _ hT tendsto_const_nhds) _ (half_pos hε)
  filter_upwards [tend,hfv T hT] with i hi hv
  have hu := (h.defect_bound hM T hT).2
  rw [← Real.dist_eq] at hu hv
  rw [dist_comm] at hv
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
  rw [add_div] at hsmall
  linarith
end Air
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Width -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# From Bose prices to Gaussian width

Compare scores −1 and −2 on a flat. Difference reads off width
from dyadic growth, and also equals integral of clipped support
against homogeneous momentum.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose

open Chip Momentum MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def ridge (o : E) (s : Finset E) (k : E) :=
  ⨆ x : s, ⟪(x:E)-o,k⟫

variable {o : E} {s : Finset E}

private lemma ridge_le (ho : o ∈ s) (k : E) (r : ℝ) :
    ridge o s k ≤ r ↔ ∀ x ∈ s, ⟪x-o,k⟫ ≤ r := by
  let : Nonempty s := ⟨⟨_,ho⟩⟩
  simp [ridge, ciSup_le_iff (Set.finite_range _).bddAbove]

private lemma ridge_nn (ho : o ∈ s) (k : E) : 0 ≤ ridge o s k := by
  simpa using (ridge_le ho k _).mp le_rfl o ho

private lemma ridge_smul (ho : o ∈ s) (k : E) {a : ℝ} (ha : 0 < a) :
    ridge o s (a • k) = a * ridge o s k := by
  apply eq_of_forall_ge_iff
  intro r
  rw [ridge_le ho, ← le_div_iff₀' ha,ridge_le ho]
  simp_rw [real_inner_smul_right,le_div_iff₀' ha]

private def cap (x : ℝ) : ℝ := max (x-1) 0 - max (x-2) 0

private lemma cap_small (x : ℝ) : |cap x| ≤ 1 := by
  rw [cap,abs_le]
  constructor <;> grind

private lemma cap_nonneg (x : ℝ) : 0 ≤ cap x :=
  sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

private def row0 (o : E) : Pair E := ⟨o,0⟩

private def probes (s : Finset E) (a : ℝ) : Finset (Pair E) :=
  s.image (fun x => ⟨x,-a⟩)

private lemma probes_gain (ho : o ∈ s) (a : ℝ) (k : E) :
    gain (row0 o) (probes s a) k = max (ridge o s k-a) 0 := by
  apply eq_of_forall_ge_iff
  intro r
  rw [gain_le_iff,max_le_iff,and_comm,sub_le_iff_le_add,ridge_le ho]
  simp [row0,probes,← sub_eq_add_neg]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma probes_good (o : E) (s : Finset E) {a : ℝ} (ha : 0 < a) :
    Good (row0 o) (probes s a) := by simp [Good,row0,probes,ha]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma ridge_meas (o : E) (s : Finset E) : Measurable (ridge o s) := by
  unfold ridge
  fun_prop

private lemma ridge_integrable (ho : o ∈ s) :
    Integrable (ridge o s) (stdGaussian E) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : s => ‖(x:E)-o‖)).bddAbove
  refine (IsGaussian.integrable_id.norm.const_mul C).mono'
    (ridge_meas o s).aestronglyMeasurable (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (ridge_nn ho k),ridge_le ho]
  intro x hx
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC ⟨⟨x,hx⟩,rfl⟩) (norm_nonneg _))

private lemma ridge_gwidth (ho : o ∈ s) :
    Real.sqrt (2 * Real.pi) * (∫ k, ridge o s k ∂stdGaussian E) = gwidth s := by
  have e k : (⨆ x : s, ⟪(x:E),k⟫) = ridge o s k + ⟪o,k⟫ := by
    let : Nonempty s := ⟨⟨_,ho⟩⟩
    apply eq_of_forall_ge_iff
    intro r
    rw [ciSup_le_iff (Set.finite_range _).bddAbove,← le_sub_iff_add_le, ridge_le ho]
    simp [inner_sub_left]
  have hi : Integrable (fun x => x) (stdGaussian E) := IsGaussian.integrable_id
  unfold gwidth
  simp_rw [e]
  rw [integral_add (ridge_integrable ho) (hi.const_inner o),integral_inner hi o,
    integral_id_stdGaussian,inner_zero_right,add_zero]

open Set


private lemma ridge_tail (ho : o ∈ s) {a : ℝ} (ha : 0 < a) :
    Λ E {k | a < ridge o s k} = ENNReal.ofReal (gwidth s / a) := by
  have hm := measurableSet_lt (measurable_const (a:=a)) (ridge_meas o s)
  have hn : {k | a < ridge o s k} ⊆ {(0:E)}ᶜ := by
    rintro k hk (e : k = 0)
    subst k
    exact ha.not_ge ((show a < ridge o s 0 from hk).le.trans
      ((ridge_le ho _ _).mpr (by simp)))
  rw [Λ,Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left hn,
    Measure.map_apply (by unfold scaleInv; fun_prop) hm,
    Measure.prod_apply (hm.preimage (by unfold scaleInv; fun_prop))]
  have eq : gwidth s / a = ∫ k, scaleInv a * ridge o s k ∂stdGaussian E := by
    rw [← ridge_gwidth ho,integral_const_mul]
    unfold scaleInv
    ring
  rw [eq,ofReal_integral_eq_lintegral_ofReal
    ((ridge_integrable ho).const_mul _)
    (.of_forall fun k => mul_nonneg (scaleInv_pos ha).le (ridge_nn ho _))]
  apply lintegral_congr_ae
  refine .of_forall (fun k => ?_)
  beta_reduce
  rw [Measure.restrict_apply ((hm.preimage (by unfold scaleInv; fun_prop)).preimage (by fun_prop))]

  have interval : volume (Ioo (0:ℝ) (scaleInv a * ridge o s k)) = _ :=
    (Real.volume_Ioo).trans (congrArg ENNReal.ofReal (sub_zero _))
  rw [← interval]
  congr 1
  ext r
  change (a < ridge o s (scaleInv r • k) ∧ 0 < r) ↔ 0 < r ∧ r < scaleInv a * ridge o s k
  rw [and_comm]
  refine and_congr_right fun hr => ?_
  rw [ridge_smul ho k (scaleInv_pos hr)]
  unfold scaleInv
  field_simp


private lemma integral_cap (ho : o ∈ s)
    (hi : Integrable (fun k => cap (ridge o s k)) (Λ E)) :
    (∫ k, cap (ridge o s k) ∂Λ E) = gwidth s * Real.log 2 := by
  have hg : 0 ≤ gwidth s := by
    rw [← ridge_gwidth ho]
    exact mul_nonneg (by positivity) (integral_nonneg (ridge_nn ho))
  rw [hi.integral_eq_integral_meas_lt (.of_forall fun _ => cap_nonneg _),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self) ?_]
  · trans ∫ x in Ioo (0:ℝ) 1, gwidth s * (1/(1+x))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have e : {k | x < cap (ridge o s k)} = {k | 1+x < ridge o s k} := by
        obtain ⟨a,b⟩ := hx
        ext k
        simp only [mem_ofPred_eq,cap]
        grind
      have hp : 0 < 1+x := add_pos zero_lt_one hx.1
      simp only [measureReal_def,e,ridge_tail ho hp,ENNReal.toReal_ofReal (div_nonneg hg hp.le)]
      ring

    · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) 1,
        integral_one_div]
      · norm_num
      · norm_num [uIcc]
  · intro x hx
    have hx' : 1 ≤ x := le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩)
    have e : {k | x < cap (ridge o s k)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ => not_lt.mpr (((le_abs_self _).trans (cap_small _)).trans hx')
    rw [e]; simp

variable {ι : Type*} {K S : Type} [Field K]

lemma Air.width_of_doubling (hd : Doubling S K) (A : Air ι E K S)
    (s : Finset E) (hs : s.Nonempty) :
    Tendsto (fun i => A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)) := by
  obtain ⟨o,ho⟩ := hs
  let w i := A.width i (s.image (A.site i))
  let f a i T := thermal (A.price i) (A.site i) T (row0 o) (probes s a)
  have hf a (ha : 0 < a) : A.Echo (f a) w (fun k => max (ridge o s k - a) 0) := by
    have he : sites (row0 o) (probes s a) = s := by
      simp [sites,row0,probes,Finset.image_image,Function.comp_def,ho]
    simpa only [w,he,show gain (row0 o) (probes s a) = _ from funext (probes_gain ho a)]
      using A.echo hd (probes_good o s ha)

  have hh : A.Echo (f 1 - f 2) (w-w) (fun k => cap (ridge o s k)) :=
    (hf _ zero_lt_one).sub (hf _ zero_lt_two)
  have hb := fun k => cap_small (ridge o s k)
  have hi := (hh.defect_bound hb 1 zero_lt_one).1
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  suffices h : Tendsto (fun i => w i * Real.log 2) A.u (𝓝 (gwidth s * Real.log 2)) by
    simpa only [mul_div_cancel_right₀ _ hl] using h.div_const (Real.log 2)
  obtain ⟨c,hc⟩ := (hf _ zero_lt_two).doubles
  rw [← integral_cap ho hi]
  apply hh.pin ⟨_,hb⟩ c
  intro T hT
  refine .of_forall fun i => ?_
  have e : f 1 i T = f 2 i (2*T) := by
    have e : (-1:ℝ)/T = (-2)/(2*T) := by field_simp
    simp [f,thermal,probes,row0,Finset.image_image,Function.comp_def,billPair,e]
  change |f 1 i T - _ - _| ≤ _
  rw [e]
  exact hc i T hT
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Bose_Assembly -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Doubling theorem and high temperature width -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose

open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Jet
open scoped Classical

variable {S K X : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) (σ : X → S)

private lemma shifted {t : ℝ} (ht : 0 < t) {r : Pair X} {F} (h : Good r F) (c : ℝ) :
    thin P (σ r.site) (fun p : F => σ p.val.site)
      ((r.score-c)/t) (fun p => (p.val.score-c)/t)
      = (thermal P σ t r F : EReal) := by
  rw [coe_thermal _ h _ ht]

  rw [← model_adjust _ _ _ (-(c/t)), Finset.image_image,
    model_index _ _ _ (fun p : F => adjust (-(c/t)) (billPair σ t p)) (by intro; simp)]
  unfold thin Device.bill Device.price
  apply P.sector_equiv (.prodComm ..)
  · exact (fun _ _ _ h => ⟨h.2,h.1⟩)
  · rintro ⟨e,d⟩
    change (∏ i, Polynomial.X ^ d i).coeff e = if ∑ i, d i = e then 1 else 0
    rw [Finset.prod_pow_eq_pow_sum,Polynomial.coeff_X_pow]
    exact if_congr eq_comm rfl rfl
  · rintro ⟨e,d⟩
    change -((r.score-c)/t)*e + ∑ i : F, ((i.val.score-c)/t) * d i =
      ∑ i : F, (i.val.score/t + -(c/t))*d i - (r.score/t + -(c/t))*e
    simp_rw [sub_div,sub_eq_add_neg]
    ring

theorem doubling (S K : Type) [Field K] : Doubling S K := by
  intro X r F h
  obtain ⟨b,hb⟩ := ((insert r F).finite_toSet.image Pair.score).bddBelow
  refine ⟨(max (∑ p : F, (p.val.score - b)) (∑ p : F, -(p.val.score-r.score))) / 2, ?_⟩
  intro W v P σ t ht
  let site := fun p : F => σ p.val.site
  let row := σ r.site
  let d c := (r.score - c) / (2*t)
  let a c (p : F) := (p.val.score - c) / (2*t)
  let fee := W ((sites r F).image σ) * Real.log 2
  let f u := thermal P σ u r F
  have ht' := mul_pos zero_lt_two ht
  have e c : thin P row site (d c) (a c) = (f (2*t) : EReal) :=
    shifted P σ ht' h c
  have e' c : thick P row site (d c) (a c) = (↑(f t + fee) : EReal) := by
    have ht2 x : 2 * (x / (2*t)) = x / t := by ring
    have es : insert row (Finset.univ.image site) = (sites r F).image σ := by
      ext
      simp [sites,row,site]
    rw [thick_eq,es,EReal.coe_add]
    unfold d a
    simp_rw [ht2]
    exact congrArg (· + (fee : EReal)) (shifted P σ ht h c)

  change |f (2*t) - f t - fee| ≤ _
  rw [show ∀ x : ℝ, x/2/t=x/(2*t) from fun _ => by ring,abs_le]
  constructor
  · have hh := thick_le P row site (a r.score) (fun p =>
      div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((h p.val p.property).elim (·.le) (fun h => le_of_eq (congrArg _ h))))
        ht'.le)
    rw [← show d r.score = 0 by simp [d], e',e, ← EReal.coe_add,EReal.coe_le_coe_iff] at hh
    unfold a at hh
    simp_rw [← neg_div, ← Finset.sum_div] at hh
    exact (neg_le_neg (div_le_div_of_nonneg_right (le_max_right ..) ht'.le)).trans
      (show -((∑ p : F, -(p.val.score-r.score)) / (2*t)) ≤ _ by linarith)
  · have hn (p) (hp : p ∈ insert r F) := div_nonneg (sub_nonneg.mpr (hb ⟨p,hp,rfl⟩)) ht'.le
    have hh := thin_le P row site (d b) (a b) (hn _ (by simp))
      (fun p => hn _ (Finset.mem_insert_of_mem p.property))
    rw [e',e,← EReal.coe_add,EReal.coe_le_coe_iff] at hh
    unfold a at hh
    rw [← Finset.sum_div] at hh
    exact le_trans (by linarith)
      (div_le_div_of_nonneg_right (le_max_left ..) ht'.le)


open MeasureTheory Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Air.width_limit {ι : Type*} (A : Air ι E K S)
    (s : Finset E) (hs : s.Nonempty) :
    Tendsto (fun i => A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)) :=
  A.width_of_doubling (doubling S K) s hs

/-- Width formula on any Euclidean slice of an OAI.NumberTheory.ExtendedRiemannHypothesis wire price. -/
theorem width_formula (σ : E → S) (h : ∀ x y, P.d (σ x) (σ y) = dist x y)
    (s : Finset E) (hs : s.Nonempty) : W (s.image σ) = gwidth s :=
  tendsto_nhds_unique tendsto_const_nhds ((Air.const P σ h).width_limit s hs)

end OAI.NumberTheory.RankCircuits.Bose
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Copy -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Sharp copy estimate -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Chip

private def rowAt (s : S) : Pair S := ⟨s, 0⟩
private def tagAt (s : S) : Pair S := ⟨s, -1⟩
private def tags (F : Finset S) := F.image tagAt

private lemma tags_good (s : S) (F) : Good (rowAt s) (tags F) := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact Or.inl (show (-1:ℝ)<0 by norm_num)

private lemma tags_est {s : S} {F} (hs : s ∈ F) :
    ∃ c : ℝ, ∀ n : ℕ, |thermal p id (2^n) (rowAt s) (tags F)
      - W F * (n * Real.log 2)| ≤ c := by
  obtain ⟨c,h⟩ := doubling S K _ _ (tags_good s F)
  have eq : sites (rowAt s) (tags F) = F := by
    ext
    simp [sites,rowAt,tags,tagAt]
    rintro (rfl|g); exact hs
  refine ⟨2*c + |thermal p id 1 (rowAt s) (tags F)|, fun n => ?_⟩
  have hi := (h p id).iter n 1 zero_lt_one
  simp only [mul_one,eq,Finset.image_id,div_one] at hi
  convert! (abs_add_le _ _).trans (add_le_add hi (le_refl |thermal p id 1 (rowAt s) (tags F)|)) using 2
  ring

private abbrev strip (P : Market S K) (F : Finset S) (α : Type) :=
  ∑ i ∈ F, stamp P i (@id α)

private lemma strip_read [IsAlgClosed K] [Finite α] [Nonempty α]
    {F G : Finset S} {s} (hs : s ∈ F) (sub : F ⊆ G)
    (T : ℝ) (hT : Nat.card α ≤ T) :
    strip (sectorMarket p) G α ≤ strip (sectorMarket p) F α +
      coin (thermal p id T (rowAt s) (tags G) - thermal p id T (rowAt s) (tags F)
        + G.card) := by
  let := Fintype.ofFinite α
  let P := sectorMarket p
  let A := strip P F α
  have hA : Stock A := stock_sum fun _ _ => stock_stamp ..
  have t : 0 < T := lt_of_lt_of_le (by exact_mod_cast Nat.card_pos) hT
  obtain ⟨x,hx⟩ := UnitCode.exists_code p.ultra α
  let b := billPair (id : S → S) T
  have hb : bank p (insert (b (rowAt s)) ((tags F).image b)) x ≤ A := by
    refine hA.bank_le ?_
    intro u hu

    have h : u.site ∈ F ∧ u.score ≤ 0 := by
      simp only [Finset.mem_insert,tags, Finset.image_image,Finset.mem_image] at hu
      rcases hu with rfl|⟨i,hi,rfl⟩
      · exact ⟨hs, (zero_div _).le⟩
      · exact ⟨hi, div_nonpos_of_nonpos_of_nonneg (by norm_num [tagAt]) t.le⟩
    refine (stamp_port fun i _ => add_nonpos h.2 (Real.log_nonpos (v.nonneg _) (hx.small i))).trans ?_
    exact (stamp_mono _ (g:=id) fun _ _ => congrArg x).trans
      (Finset.single_le_sum (f:=fun i => stamp P i (@id α)) (fun _ _ => (stock_stamp ..).pos) h.1)
  rw [map_add,← add_assoc]
  refine le_trans (b:=bank p ((tags G).image b) x + coin (G.card:ℝ)) ?_ ?_
  · have raw : ∑ i ∈ G, (stamp P i (@id α) + coin (-1)) ≤ bank p ((tags G).image b) x := by
      refine (stock_bank ..).gather (fun i hi => ?_)
      have e : (b (tagAt i)).score = -1/T := rfl
      rw [coin_move,neg_neg]
      refine (stamp_decode p hx (b (tagAt i)) (e.le.trans
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) t.le))).trans ?_
      exact add_le_add
        (port_le_bank (Finset.mem_image_of_mem b (Finset.mem_image_of_mem tagAt hi)))
        (coin_mono (by rw [e]; field_simp; linarith))
    simpa [strip,Finset.sum_add_distrib,← map_nsmul,nsmul_eq_mul,coin_move] using raw

  · refine add_le_add (le_trans ?_ (add_le_add hb le_rfl)) le_rfl
    apply bank_increment (coe_thermal p (tags_good s F) id t).symm
    rw [Finset.union_eq_right.mpr (Finset.image_subset_image (show tags F ⊆ tags G from Finset.image_subset_image sub))]
    exact (coe_thermal p (tags_good s G) id t).symm


private lemma strip_bound [IsAlgClosed K]
    {F G : Finset S} (hs : F.Nonempty) (sub : F ⊆ G) :
    ∃ c : ℝ, ∀ (α : Type) [Finite α] [Nonempty α],
      strip (sectorMarket p) G α ≤ strip (sectorMarket p) F α +
        coin ((W G - W F) * Real.log (Nat.card α) + c) := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨c,hc⟩ := tags_est p hs
  obtain ⟨d,hd⟩ := tags_est p (sub hs)
  refine ⟨c+d+W G * Real.log 2 + G.card, fun α _ _ => ?_⟩
  have h := Nat.card_pos (α := α)
  have k := Real.log_pos (show (1:ℝ)<2 by norm_num)
  let v := Real.log (Nat.card α)
  let n := ⌈v / Real.log 2⌉₊
  have lo : v ≤ n * Real.log 2 := (div_le_iff₀ k).mp (Nat.le_ceil _)
  have hi : ↑n - 1 < v / Real.log 2 :=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one
      (div_nonneg (Real.log_nonneg (by exact_mod_cast h)) k.le))
  have ht : (Nat.card α:ℝ) ≤ 2^n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rwa [Real.log_pow]
  refine (strip_read p hs sub _ ht).trans (add_le_add le_rfl (coin_mono ?_))

  linarith only [mul_le_mul_of_nonneg_left lo (p.width_nonneg _ ⟨s,hs⟩),
    mul_le_mul_of_nonneg_left ((lt_div_iff₀ k).mp hi).le (p.width_nonneg _ ⟨s,sub hs⟩),
    abs_le.mp (hc n), abs_le.mp (hd n)]

private lemma amortize {x y : EReal} {c : ℝ}
    (h : ∀ n : ℕ, n • x ≤ n • y + c) : x ≤ y := by
  by_contra! lt
  obtain ⟨a,ha1,ha2⟩ := EReal.exists_between_coe_real lt
  obtain ⟨b,hb1,hb2⟩ := EReal.exists_between_coe_real ha2
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(b-a))
  rw [div_lt_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb1))] at hn
  have h' := (nsmul_le_nsmul_right hb2.le n).trans ((h n).trans
    (add_le_add_left (nsmul_le_nsmul_right ha1.le n) _))

  rw [← EReal.coe_nsmul,← EReal.coe_nsmul,← EReal.coe_add,
    EReal.coe_le_coe_iff,nsmul_eq_mul,nsmul_eq_mul] at h'
  linarith

variable [IsAlgClosed K] [Finite α] [Nonempty α]

private lemma strip_copy {F G : Finset S} (hs : F.Nonempty) (sub : F ⊆ G) :
    strip (sectorMarket p) G α ≤ strip (sectorMarket p) F α +
      coin ((W G - W F) * Real.log (Nat.card α)) := by
  obtain ⟨c,h⟩ := strip_bound p hs sub
  have pow (I : Type) [Fintype I] (F : Finset S) :
      repeatBy I (strip (sectorMarket p) F α) = strip (sectorMarket p) F (I → α) := by
    simp only [strip,map_sum,repeatBy_stamp]; rfl
  refine cost_ext fun x => amortize (c:=c) fun n => ?_
  rw [← add_assoc x, cost_coin,nsmul_add,add_assoc,← EReal.coe_nsmul, ← EReal.coe_add]
  have q := cost_mono (add_le_add_right (h (Fin n → α)) (repeatBy (Fin n) x))
  rw [← add_assoc, cost_coin,← pow, ← pow, ← map_add, ← map_add,
    cost_repeatBy, cost_repeatBy,Fintype.card_fin,Nat.card_fun,Nat.card_fin,
    Nat.cast_pow,Real.log_pow,mul_left_comm _ (n:ℝ),← nsmul_eq_mul] at q
  exact q


/-- Copy a reading to more sites. -/
lemma stamps_copy {F G : Finset S} (hs : F.Nonempty) (sub : F ⊆ G)
    {X : Type} (f : α → X) :
    ∑ i ∈ G, stamp (sectorMarket p) i f ≤
      ∑ i ∈ F, stamp (sectorMarket p) i f +
      coin ((W G - W F) * Real.log (Nat.card (Set.range f))) := by
  have e (i : S) :
      stamp (sectorMarket p) i ((@id _) ∘ Set.rangeFactorization f) =
        stamp (sectorMarket p) i f :=
    stamp_congr i (by simp)
  simpa only [strip,map_add,map_sum,pre_coin,pre_stamp,e] using
    pre_le_pre (Set.rangeFactorization f) (strip_copy p hs sub)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Wire -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Wire routing -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


namespace Inner
scoped instance decSite : DecidableEq S.Site := fun _ _ => Classical.propDecidable _
variable (d : Inner K L) (m : Mean (d.Rep S))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def air (p : d.Rep S) (a : S.Apt E) :
    Air (d.State S) (FloorSpace E) L S.Site where
  u := p.u
  site _ := a.site
  av := d.w
  width i := i.price.width
  price := d.price
  metric x y := p.good.step (.apt a x y)

lemma limit_width [MeasurableSpace E] [BorelSpace E] (p : d.Rep S)
    (a : S.Apt E) {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    Tendsto (fun i => i.price.width (s.image a.site)) p.f (𝓝 (gwidth s)) :=
  (d.air p a).width_limit s hs

end

variable [Finite α] [Nonempty α]

lemma toll_wire {I : Type} [Fintype I] [Nonempty I] (a : I → S.Site)
    {w} (hw : Quote m (fun i => i.price.width (Finset.univ.image a)) w) :
    d.toll m (∑ j, record (a j) (@id α)) = w * Real.log (Nat.card α) := by
  refine (Quote.rate ?_)
  refine (hw.mul_const _).congr (fun i => ?_)
  simp only [spot,map_sum,raw_record,cost_stamps,EReal.toReal_coe]
  exact congrArg (· * _) (d.width i (Finset.univ_nonempty.image a)).symm


lemma toll_pair {p q : S.Site} {w} (h : Scene.Step p q w) :
    d.toll m (record p (@id α) + record q id) = w * Real.log (Nat.card α) := by
  let a (b : Bool) := if b then p else q
  have hw : Quote m (fun i => i.price.width (Finset.univ.image a)) w := by
    simpa [a,QPrice.dist] using step_quote m h
  simpa [a] using d.toll_wire (α:=α) m a hw

lemma raw_copy (i : d.State S) {x : Config S K α} {I : Type} (a : I → S.Site)
    {s r : Finset I} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ j ∈ s, x.Holds (a j) f) :
    d.raw i (x + ∑ j ∈ r, record (a j) f) ≤ d.raw i x +
      coin ((i.price.width (r.image a) - i.price.width (s.image a)) * rangeLog f) := by
  have := d.algClosed
  have hh : Hand (d.raw i x) (∑ k ∈ s.image a, stamp _ k f) := by
    refine hand_sum fun k hk => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact d.raw_hand i (h j hj)
  simp only [map_add,map_sum,raw_record]
  refine hh.pay (le_trans ?_ (stamps_copy (d.price i) (hs.image a)
    (Finset.image_subset_image hr) f))
  exact (stock_sum (fun _ _ => stock_stamp ..)).gather (fun _ hj =>
    Finset.single_le_sum (f:=fun k => stamp (d.market i) k f) (fun _ _ => (stock_stamp ..).pos) (Finset.mem_image_of_mem a hj))


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (a : S.Apt E)

lemma toll_diag {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    d.toll m (∑ j ∈ s, record (a.site j) (@id α)) =
      gwidth s * Real.log (Nat.card α) := by
  have := hs.to_subtype
  rw [← Finset.sum_coe_sort]
  apply d.toll_wire
  refine quote m (fun p => ?_)
  rw [show Finset.univ.image (fun j : s => a.site j) = s.image a.site by ext; simp]
  exact d.limit_width p a hs

lemma toll_copy {x : Config S K α} (hx : x.Valid)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ j ∈ s, x.Holds (a.site j) f) :
    d.toll m (x + ∑ j ∈ r, record (a.site j) f)
      ≤ d.toll m x + (gwidth r - gwidth s) * rangeLog f :=
  d.toll_le_pay m (hx.add (by simp)) hx
    (quote m fun p => ((d.limit_width p a (hs.mono hr)).sub (d.limit_width p a hs)).mul_const _)
    (fun i => d.raw_copy i a.site hs hr h)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Rent -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Book rentals and split payments -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)

section
variable {X Y : Type}
lemma row_mem (A : Book X) : A.row ∈ A.pairs := Finset.mem_insert_self ..
lemma cozy (A : Book X) : Good A.row A.pairs :=
  Good.insert (fun p hp => Or.inl (A.strict p hp))

lemma cozy_more {A : Book X} {q : Pair X} (hl : q.score < A.row.score) :
    Good A.row (A.pairs ∪ {q}) := by
  simpa [Good,hl] using cozy A

lemma pairs_map (A : Book X) (f : X → Y) :
    (A.map f).pairs = A.pairs.image (Pair.map f) := by simp [Book.pairs,Book.map]

lemma fits_map {A B : Book X} (h : A.Fits B) (f : X → Y) : (A.map f).Fits (B.map f) := by
  rw [Book.Fits,pairs_map,pairs_map]
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨r,hr,e⟩ := h p hp
  exact ⟨_,Finset.mem_image_of_mem _ hr,congrArg f e.1,e.2⟩

end

def heat := billPair (@id S.Site) i.t

def web (A : Book S.Site) := A.pairs.image (d.heat i)

lemma snug (A : Book S.Site) : insert (d.heat i A.row) (d.web i A) = d.web i A :=
  Finset.insert_eq_of_mem (Finset.mem_image_of_mem _ (row_mem A))

variable {A B : Book S.Site} {q p : Pair S.Site}

lemma heat_fits (h : p.Fits q) : (d.heat i p).Fits (d.heat i q) :=
  ⟨h.1,div_le_div_of_nonneg_right h.2 (by positivity)⟩

lemma web_fits (h : A.Fits B) :
    ∀ p ∈ d.web i A, ∃ q ∈ d.web i B, Pair.Fits p q := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,hq,hf⟩ := h u hu
  exact ⟨_,Finset.mem_image_of_mem _ hq,d.heat_fits i hf⟩

def rent (A : Book S.Site) := thermal (d.price i) id i.t A.row A.pairs

def rentUp (A : Book S.Site) (q : Pair S.Site) :=
  thermal (d.price i) id i.t A.row (A.pairs ∪ {q})

def rise (A : Book S.Site) (q : Pair S.Site) := d.rentUp i A q - d.rent i A

lemma rent_eq (A : Book S.Site) :
    model (d.price i) (d.heat i A.row) (d.web i A) = d.rent i A :=
  (coe_thermal _ (cozy A) _ (Nat.cast_pos.mpr i.pos)).symm

lemma rentUp_eq (hl : q.score < A.row.score) :
    model (d.price i) (d.heat i A.row) (d.web i A ∪ {d.heat i q}) = d.rentUp i A q := by
  rw [rentUp,coe_thermal _ (cozy_more hl) _ (Nat.cast_pos.mpr i.pos),
    Finset.image_union, Finset.image_singleton]
  rfl

variable {V : Type} [CommRing V] [Algebra L V]

lemma rise_pay (hl : q.score < A.row.score) (x : V) :
    port (d.price i) (d.heat i q) x ≤
      bank (d.price i) (d.web i A) x + coin (d.rise i A q) := by
  simpa only [bank_singleton,snug,rise] using bank_increment (d.rent_eq i A) (d.rentUp_eq i hl) x

/-- Split with row consumed and dummy removed. -/
def fold (s : Split S.Site) (x : V) : Asset (d.market i) V :=
  mint _ (mask (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} x) +
    coin (-d.rentUp i s.B s.lo)

lemma fold_nonneg (s : Split S.Site) (x : V) : 0 ≤ d.fold i s x := by
  have h := via (mask_high (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} x)
  rw [model_coin _ _ (d.rentUp_eq i s.strict)] at h

  rw [fold,← coin_move,zero_add]
  exact h

private lemma refund {x y : EReal} {a b c : ℝ} (h : x + a ≤ y + b + c) :
    x ≤ y + ↑(c-a+b) := by
  simpa only [add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero,
    show b + (c + -a) = c-a+b by ring] using add_le_add_left h ((-a : ℝ) : EReal)

lemma fold_pay (s : Split S.Site) (hf : A.Fits s.B) (hl : s.lo.score < A.row.score) (x : V) :
    d.fold i s x ≤
      bank (d.price i) (d.web i A) x +
        coin (d.rise i A s.lo - d.rise i s.B s.lo) := by
  rw [fold,coin_move,neg_neg,add_assoc,← map_add,rise,rise,
    show ∀ a b c : ℝ, a - (b-c) + b = a + c by intros; ring]
  refine via_fee fun R => refund ?_
  have h := mask_bill_le (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo}
    R x (d.heat i A.row) (d.web i A) (by rw [snug,snug]; exact d.web_fits i hf)
  rwa [snug,rent_eq,rent_eq,d.rentUp_eq i hl] at h

variable {α : Type} {m : Sensor K α}

lemma heat_plus : d.heat i (plus S m) = front S i.t m := by
  simp [heat,billPair,plus,front,neg_div,mul_comm]

lemma heat_minus : d.heat i (minus S m) = rear S i.t m := by
  simp [heat,billPair,minus,rear,mul_comm]

lemma fold_sensor (hm : 0 < m.size) (x : V) :
    d.fold i (sensorSplit S hm) x =
      scope (d.price i) (front S i.t m) (rear S i.t m) x + coin (-d.trim i m) := by
  have h := d.rentUp_eq i (sensorSplit S hm).strict
  have ew : d.web i (sensorSplit S hm).B = insert (rear S i.t m) ∅ := by
    simp [sensorSplit,web,Book.pairs,Book.single,heat_minus]
  have er : d.heat i (sensorSplit S hm).B.row = rear S i.t m := d.heat_minus i
  have ef : d.heat i (sensorSplit S hm).lo = front S i.t m := d.heat_plus i
  rw [er,ew,ef,Finset.insert_union,model_insert,
    model_pulse _ (d.low i hm.le), EReal.coe_eq_coe_iff] at h
  rw [fold,← h,er,ew,ef,trim,scope_mask]
  congr 1
  exact same (row_bundle_fold ..)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Board -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Compiling Chip extras onto spools -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

/-- Tap segment. -/
def prong (p : Pair S.Site) (z : Signal R L α) : Rack (d.market i) R α :=
  port (d.price i) (d.heat i p) (route z)

/-- Split segment. -/
def fork (r : R) (s : Split S.Site) (z : Signal R L α) : Rack (d.market i) R α :=
  Spool.packet (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} r (route z) +
    coin (-d.rentUp i s.B s.lo)

def solder : Extra S R L α → Rack (d.market i) R α
| .tap z p => d.prong i (p n) z
| .split r z s => d.fork i r (s n) z

def solders : Extras S R L α →+ Rack (d.market i) R α where
  toFun t := (t.map (d.solder i n)).sum
  map_zero' := by simp
  map_add' := by simp

/-- Configuration board with extras. -/
def board (c : Config S K α) (t : Extras S R L α) :=
  plant (d.raw i c) + d.solders i n t

variable (c : Config S K α) (t : Extras S R L α)

lemma solders_one (e : Extra S R L α) : d.solders i n {e} = d.solder i n e := by
  change (Multiset.map (d.solder i n) {e}).sum = d.solder i n e
  simp

lemma board_empty : d.board (R:=R) i n c 0 = plant (d.raw i c) := by simp [board]

lemma board_add (x : Config S K α) (w : Extras S R L α) :
    d.board i n (c+x) (t+w) = d.board i n c t + d.board i n x w := by
  simp [board]
  exact add_add_add_comm ..

lemma board_more (x : Config S K α) :
    d.board i n (c+x) t = d.board i n c t + plant (d.raw i x) := by
  rw [board,map_add,map_add,board,add_right_comm]

lemma board_tap (z p) :
    d.board i n c (t + {.tap z p}) = d.board i n c t + d.prong i (p n) z := by
  rw [board,map_add,solders_one,← add_assoc]
  rfl

lemma board_split (r z s) :
    d.board i n c (t + {.split r z s}) = d.board i n c t + d.fork i r (s n) z := by
  rw [board,map_add,solders_one,← add_assoc]
  rfl

lemma solder_pull (f : β → α) (e : Extra S R L α) :
    d.solder i n (e.pull f) = issue (link f) (d.solder i n e) := by
  cases e with
  | tap => rw [Extra.pull,solder,solder,prong,prong,route_pull,issue_port]
  | split => rw [Extra.pull,solder,solder,fork,fork,map_add,issue_coin,route_pull,link_packet]

lemma board_pull [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : β → α) :
    d.board i n (Config.pull f c) (t.map (Extra.pull f)) = issue (link f) (d.board i n c t) := by
  change plant (d.raw i (Config.pull f c)) + (Multiset.map (d.solder i n) (t.map (Extra.pull f))).sum =
    issue (link f) (plant (d.raw i c) + (Multiset.map (d.solder i n) t).sum)
  simp [plant_pre, map_multiset_sum, solder_pull]

variable {t}

lemma solder_wound {e : Extra S R L α} {a} (h : e.vars ⊆ a) : Wound a (d.solder i n e) := by
  cases e with
  | tap => exact wound_port (uses_route h)
  | split =>
    rw [Extra.vars,insert_subset_iff] at h
    exact (wound_packet _ _ _ _ (uses_route h.2) h.1).add (wound_coin ..)

lemma board_wound {a} (h : used t ⊆ a) : Wound a (d.board i n c t) := by
  refine (wound_plant ..).add ?_
  induction t using Multiset.induction_on with
  | empty => rw [map_zero]; exact wound_zero _
  | cons e t ih =>
    simp [used] at h
    rw [← Multiset.singleton_add,map_add,solders_one]
    exact (d.solder_wound i n h.1).add (ih (by simpa [used] using h.2))

lemma board_fresh [Finite α] {z : Signal R L α} {r} (hr : r ∉ used t) (hz : r ∉ vars z)
    (s) :
    play (d.board i n c (t + {.split r z s})) =
      play (d.board i n c t + d.fold i (s n) (route z)) := by
  rw [board_split,fork,fold,← add_assoc,← add_assoc,play_coin,play_coin,
    play_packet _ _ _ _ (d.board_wound i n c subset_union_left) (uses_route subset_union_right)
      (by simp [hr,hz])]

variable {z : Signal R L α} {p : Pair S.Site}

lemma stock_prong : Stock (d.prong i p z) := stock_port ..

lemma solder_has {e : Extra S R L α} (h : e.Has n z p) :
    Hand (d.solder i n e) (d.prong i p z) := by
  cases e with
  | tap =>
    obtain ⟨rfl,hf⟩ := h
    exact (stock_port ..).hand.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)
  | split r w s =>
    rw [solder,fork,Spool.packet,bank_singleton,prong]
    rcases h with ⟨rfl,q,hq,hf⟩ | ⟨rfl,hf⟩
    · rw [route_variableAt,port_neg]
      refine (Stock.hand (stock_bank ..)).more.more.more.free (stock_port ..).pos ?_
      exact (port_fit _ (d.heat_fits i hf) _).trans (port_le_bank (Finset.mem_image_of_mem _ hq))
    · rw [map_sub,route_variableAt,sub_neg_eq_add]
      exact (stock_port ..).hand.before.more.more.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)

lemma board_has (h : Has t n z p) : Hand (d.board i n c t) (d.prong i p z) := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [board, ← Multiset.singleton_add,map_add,solders_one]
  exact (d.solder_has i n h).more.before

lemma board_has_book {A : Book S.Site} (h : HasBook t n z A) :
    Hand (d.board i n c t) (bank (d.price i) (d.web i A) (route z)) := by
  rw [bank_sum]
  refine hand_sum fun p _ => ?_
  rcases p with ⟨p,hp⟩
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  exact d.board_has i n c (h q hq)

variable {m : Sensor K α}

lemma board_sensor :
    d.board i n (c + Config.sensor m) t =
      d.board i n c t +
      (scope (d.price i) (front S i.t m) (rear S i.t m) (route (reading d.σ m)) +
        coin (-d.trim i m)) := by
  rw [board_more,raw_sensor,lens,openSensor,map_add,plant_coin,plant,issue_scope,reading,route_ofFun]
  rfl

lemma board_free_sensor (hm : 0 < m.size) (h : Has t n z (minus S m))
    (g : Has t n (reading d.σ m - z) (plus S m)) :
    d.board i n (c + Config.sensor m) t = d.board i n c t := by
  apply le_antisymm
  · rw [board_sensor]
    refine ((d.board_has i n c h).add (d.board_has i n c g)).take ?_
    rw [coin_move,neg_neg,prong,prong,heat_minus,heat_plus]
    convert! scope_supply (d.price i) (d.low i hm.le) (route z) (route (reading d.σ m - z)) using 2
    rw [map_sub,add_sub_cancel]
  · rw [board_more,raw_sensor]
    have hn : 0 ≤ plant (R:=R) (d.lens i m) := by simpa using plant_le_plant (R:=R) (d.lens_nn i hm.le)
    exact le_add_of_nonneg_right hn
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Flow_Test -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

/-- The available probe types, with their value groups. -/
structure Ports where
  Label : Type 1
  Val : Label → Type
  [group (p) : AddCommGroup (Val p)]

instance (x : Ports) (i : x.Label) : AddCommGroup (x.Val i) := x.group i

inductive Band (P : Ports)
  | exact (A : Type)
  | probe (p : P.Label)

abbrev Band.Val {P} : Band P → Type
  | .exact A => A
  | .probe p => P.Val p

structure Read (P : Ports) (Ω : Type) where
  depth : ℝ
  band : Band P
  fn : Ω → band.Val

/-- Test requests combined by multiset sum. -/
def Test (P : Ports) (Ω : Type) := Multiset (Read P Ω)

variable {P : Ports} {Ω X Y : Type}

def Read.exact {A : Type} (d : ℝ) (f : Ω → A) : Read P Ω :=
  ⟨d, .exact A, f⟩

def Read.probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Read P Ω :=
  ⟨d, .probe p, f⟩

def Read.pull (r : Read P Ω) (f : X → Ω) : Read P X :=
  ⟨r.depth, r.band, r.fn ∘ f⟩

def Read.retime (r : Read P Ω) (h : ℝ → ℝ) : Read P Ω :=
  ⟨h r.depth, r.band, r.fn⟩

namespace Test

instance : AddCommMonoid (Test P Ω) := inferInstanceAs (AddCommMonoid (Multiset _))
instance : Membership (Read P Ω) (Test P Ω) := inferInstanceAs (Membership _ (Multiset _))
instance : Singleton (Read P Ω) (Test P Ω) := inferInstanceAs (Singleton _ (Multiset _))

def reads (T : Test P Ω) : Multiset (Read P Ω) := T

def exact {A : Type} (d : ℝ) (f : Ω → A) : Test P Ω := {Read.exact d f}

def probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Test P Ω :=
  {Read.probe d p f}

def pull (T : Test P Ω) (f : X → Ω) : Test P X := T.reads.map (·.pull f)
def retime (T : Test P Ω) (h : ℝ → ℝ) : Test P Ω := T.reads.map (·.retime h)
def shift (T : Test P Ω) (t : ℝ) : Test P Ω := T.retime (· + t)

def Bounded (T : Test P Ω) (d : ℝ) : Prop := ∀ r ∈ T, r.depth ≤ d

/-! Recoverability

Each test T generates:
* exact information at depth d, i.e. a relation by agreement on all exact
reads at depth ≥ d;
* probes known at d, formed by combining given probes and exact information
at depth ≥ d, allowing subtraction in each probe value group.
-/

def Agree (T : Test P Ω) (d : ℝ) (a b : Ω) : Prop :=
  ∀ ⦃e⦄, d ≤ e → ∀ ⦃A⦄ ⦃f : Ω → A⦄, Read.exact e f ∈ T → f a = f b

def Determines (T : Test P Ω) (d : ℝ) (f : Ω → X) : Prop :=
  ∀ ⦃a b⦄, T.Agree d a b → f a = f b

inductive Can (T : Test P Ω) : Read P Ω → Prop
  | determined {r} : T.Determines r.depth r.fn → Can T r
  | givenProbe {d e p f} : d ≤ e → Read.probe e p f ∈ T → Can T (.probe d p f)
  | subProbe {d p f g} :
      Can T (.probe d p f) → Can T (.probe d p g) → Can T (.probe d p (f - g))

instance : LE (Test P Ω) := ⟨fun S T ↦ ∀ ⦃r⦄, r ∈ S → T.Can r⟩

/-- A convenient intrinsic notion of additivity of tests. -/
def Additive [AddCommGroup X] (T : Test P X) : Prop :=
  T.pull (fun p : X × X ↦ p.1 - p.2) ≤ T.pull Prod.fst + T.pull Prod.snd

end Test
end OAI.NumberTheory.RankCircuits.Flow
end
end
end
