import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase24
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase23
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase22
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase26
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase25
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase28
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase27

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_Apex_Relay_Guard -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

open DeskTheory DeskTheory.Proof ANG Config

namespace Cabin
variable [NumberField K] {H : Config.Costs S K} {v : FinEmb K two}

variable (K) (P : Cabin C α)
variable (d : ℝ) (t : A.Wire → ℝ) (m : ℝ)

variable [Fintype A.Wire]
section
omit [NumberField K]

/-- Extra wall/back taps used to apply the literal comparison. -/
def guard : Config S K α :=
  (∑ q, ∑ f ∈ (C.color q).faces, record (here a (dab (C.color q) d f)) (P.send q))
    + ∑ i, record (S.core (-(t i))) (P.wire i)

lemma guard_comp {β : Type} (f : β → α) :
    pull f (P.guard K d t) = (P.comp f).guard K d t := by
  simp only [guard, map_add,map_sum,pull_record,send_comp]
  rfl

lemma good_guard : (P.guard K d t).Good := by simp [guard]

variable {K}

lemma shield_guard {x : Config S K α} (h : ∀ q, x.Holds (S.core 0) (P.send q)) :
    P.Shield d (x + P.guard K d t) :=
  ⟨fun q => (h q).add, fun q _ hf =>
    (holds_sum (Finset.mem_univ q) (holds_sum hf holds_record)).add.add_left⟩

lemma back_guard (x : Config S K α) :
    P.Back t (x + P.guard K d t) :=
  fun i => (holds_sum (Finset.mem_univ i) holds_record).add_left.add_left

end
variable {K}

/-- Free by hue moves. -/
lemma offer_guard (hd : 0 < d) (ht : ∀ i, 0 ≤ t i)
    {b : Booth H α} (col : ∀ q, Hue a b.x (C.color q) (P.send q))
    {x : Config S K α} (h : ∀ q, x.Holds (S.core m) (P.send q)) :
    Offer b x (shift m (P.guard K d t)) 0 := by
  have base (q) : Offer b x (tap a (P.send q) (m • coord none)) 0 := by
    rw [tap,here_vertical]
    exact Offer.read (h q)
  have sum0 {i : Type} {s : Finset i} {y : i → Config S K α}
      (hy : ∀ j ∈ s, Offer b x (y j) 0) :
      Offer b x (∑ j ∈ s, y j) 0 := by simpa using Offer.sum s y (fun _ => 0) hy
  rw [guard,map_add]
  refine (Offer.add (c := 0) (d := 0) ?_ ?_).weaken (by simp)
  · simp only [map_sum,shift_record]
    refine sum0 fun q _ => sum0 fun f hf => ?_
    rw [← here_add_vertical]
    refine (base q).move (col q) (fun s hs => ?_)
    exact (add_le_add_left (dab_low _ hd hf s hs) _).trans_eq (zero_add _)
  · simp only [map_sum,shift_record,Scene.shift_core]
    refine sum0 fun i _ => ?_
    rw [← here_vertical a]
    refine (base (.inl i)).move (col _) (fun s _ => ?_)
    simp [ht]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Relay_Station -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

open DeskTheory DeskTheory.Proof ANG Config

namespace Cabin
variable [NumberField K] {H : Config.Costs S K} {v : FinEmb K two}

variable [Fintype A.Wire]

abbrev fl (v : FinEmb K two) : Flavor K := .fin ⟨two,v⟩

/-- Pass the comparison from configurations to stations.
Include guard on both sides to apply radar in the trials; then remove since free. -/
lemma station_price (radar : Radar H v C) (kit : Kit H) (P : Cabin C α)
    (s : Station H α) (col : ∀ q, Hue a s (C.color q) (P.send q))
    (m : ℝ) {x : Config S K α} (good : x.Good)
    (held : ∀ q, x.Holds (S.core m) (P.send q)) :
    s.reel.price (fl v) (x + shift m (P.In K)) + (B.J.credit - B.toll)
      ≤ s.reel.price (fl v) (x + shift m (P.Out K)) := by
  rw [← le_sub_iff_add_le']
  refine le_of_forall_lt_imp_le_of_dense fun p hp => ?_
  rw [le_sub_iff_add_le']
  obtain ⟨d,t,hd,ht,k⟩ := radar p hp
  let plus y := x + shift m (P.guard K d t) + shift m y
  have gg := (good_shift m).mpr (P.good_guard K d t)
  have layer (y) (g : Config.Good y) : (x + shift m y).Good :=
    good.add ((good_shift m).mpr g)
  let b : Booth H α := ⟨s,some ⟨two,v⟩,kit.lab _,0⟩
  have price {u : Config S K α} (g : u.Good) : b.q u = s.reel.price (fl v) u := by
    simpa [b] using b.plain g (map_zero _)
  have swap (y) (g : Config.Good y) :
      s.reel.price (fl v) (x + shift m y) = s.reel.price (fl v) (plus y) := by
    have l := (P.offer_guard d t m hd ht (b := b) col held).le (layer y g)
    rw [price ((layer y g).add gg),price (layer y g),add_zero] at l
    unfold plus
    rw [add_right_comm x (shift m (P.guard K d t))]
    exact le_antisymm (s.ready.roll.mono _ (layer y g) gg) l
  rw [swap _ (P.good_In K),swap _ (P.good_Out K)]
  have gd (y) (g : Config.Good y) : (plus y).Good :=
    (good.add gg).add ((good_shift m).mpr g)
  refine le_of_tendsto_of_tendsto ((s.ready.roll.tendsto (fl v) (gd _ (P.good_In K))).add_const p)
    (s.ready.roll.tendsto _ (gd _ (P.good_Out K))) ?_
  filter_upwards [Clock.eventually_ge 0] with z hz
  rw [Shot.bill,Shot.bill,Reel.trial_q,Reel.trial_q,sub_add_eq_add_sub,sub_le_sub_iff_right]
  let xp := shift (-m) (s.reel.trial x z).cfg
  let Q := P.comp s.reel.port
  have repr (y) (g : Config.Good y) :
      H.cost (fl v) (s.reel.trial (plus y) z).cfg =
      H.cost (fl v) (xp + Q.guard K d t + pull s.reel.port y) := by
    rw [← H.shift _ (s.ready.roll.trial_valid (gd y g) hz) (-m)]
    simp [Reel.trial_cfg,plus,xp,pull_shift,shift_shift,guard_comp,Q,add_assoc]
  rw [repr _ (P.good_In K),repr _ (P.good_Out K), pull_In,pull_Out]
  have vx : xp.Valid := (valid_shift _).mpr (s.ready.roll.trial_valid good hz)
  refine k Q _ (vx.add (Q.good_guard K d t))
    (Q.shield_guard d t (fun q => ?_)) (Q.back_guard d t xp)
  unfold Q xp
  rw [send_comp, Reel.trial_cfg, map_add]
  apply Config.Holds.add_left
  simpa using ((held q).pull s.reel.port).shift (-m)

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Relay_Bid -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

namespace Beacon
variable [Fintype A.Wire] {v : FinEmb E.K two}

abbrev mode (v : FinEmb E.K two) : E.lex.Mode := some ⟨two,v⟩

namespace Cabin

variable (P : Cabin C E.Ω)

/-- Base: read input and exterior bits at zero. -/
def shore : Exact E.Ω := ∑ q, tap (P.send q)

/-- Out (raw-minus-exterior taps). -/
def near : Exact E.Ω := ∑ j, tap (P.air j) (beat / E.D)

/-- In (deeper input taps). -/
def far : Exact E.Ω := ∑ i, tap (P.wire i) (B.depth i / E.D)

def Legal : Prop := ∀ q, ANG.Typed (C.color q) (P.send q)

private def report (c : E.lex.Chart) (u : ℝ) :
    Exact E.Ω →+ Config E.S E.K c.ctx.Ω where
  toFun := c.manifestAt u
  map_zero' := by simp [Chart.manifestAt]
  map_add' := by simp [Chart.manifestAt]

section
variable (c : E.lex.Chart) (u : ℝ)

private lemma report_tap {α : Type} (f : E.Ω → α) (d) :
    report c u (tap f (d / E.D)) = Config.record (E.S.core (d+(-(E.D * u)))) (f ∘ c.emb) := by
  simp [report,Chart.manifestAt,tap]
  rw [mul_div_cancel₀ _ E.D_pos.ne']

private lemma report_near :
    report c u P.near = Config.shift ((-(E.D * u))) ((P.comp c.emb).Out E.K) := by
  simp [near,Out,report_tap,air_comp]

private lemma report_far :
    report c u P.far = Config.shift ((-(E.D * u))) ((P.comp c.emb).In E.K) := by
  simp [far,In,report_tap,comp]

private lemma report_held (q) :
    (report c u P.shore).Holds (E.S.core ((-(E.D * u)))) ((P.comp c.emb).send q) := by
  rw [shore,map_sum,send_comp]
  apply Config.holds_sum (Finset.mem_univ q)
  have h := report_tap c u (P.send q) 0
  rw [zero_div,zero_add] at h
  rw [h]; exact Config.holds_record

/-- Comparison up to charts. -/
private lemma raw_relay (r : Radar E.C v C)
    (col : ∀ q, ANG.Hue E.a (ANG.gallery c) (C.color q) ((P.comp c.emb).send q))
    (X : Exact E.Ω) :
    c.q (mode v) u (widen (X + (P.shore + P.far))) + (B.J.credit - B.toll) / E.Z ≤
    c.q (mode v) u (widen (X + (P.shore + P.near))) := by
  rw [c.up,c.up]
  change c.reel.up (fl v) (report c u _) / E.Z + _ ≤ c.reel.up (fl v) (report c u _) / E.Z
  rw [← add_div, div_le_div_iff_of_pos_right E.Z_pos,
    Reel.up, Reel.up, sub_add_eq_add_sub, sub_le_sub_iff_right,
    ← add_assoc X, ← add_assoc X,
    map_add _ (X + _),map_add _ (X + _),report_far,report_near]
  exact station_price r E.kit _ _ col _ (x := report c u (X + P.shore))
    (good_manifest _ _ _) (fun q => by rw [map_add]; exact (P.report_held c u q).add_left)
end

/-- Warm bid transfer, retaining shore data. -/
lemma relay (r : Radar E.C v C) {P : Cabin C E.Ω} (ok : P.Legal)
    {τ : E.lex.Trace} {x : ℝ} (b : τ.Bid (mode v) (widen (P.shore + P.near)) x) :
    τ.Bid (mode v) (widen (P.shore + P.far)) (x - (B.J.credit - B.toll) / E.Z) := by
  intro y lt
  filter_upwards [b _ (sub_lt_iff_lt_add.mp lt),
    eventually_all.mpr (fun q => (ok q).hue)] with c bid hue
  filter_upwards [bid] with κ k
  rw [τ.bill_eq,← map_add] at k ⊢
  linarith only [k, P.raw_relay c (τ.origin κ) r
    (fun q => by rw [send_comp]; exact hue q) (τ.prolog c κ)]

end Cabin
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Spirit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open ANG Wind

abbrev Dig := ZMod 2
abbrev Bits (k : ℕ) := ZMod (2 ^ k : ℕ)

variable {ι : Type} [Fintype ι]
variable {E : Studio ι} {k : ℕ}

/-- Gate per slot. -/
def Problem.slot (A : Problem ι) (f : A.X → E.Ω → Bits k)
    (g : A.Y → E.Ω → Dig) (z : A.Z) : E.Ω → Bits k :=
  ∑ᶠ x, ∑ᶠ y, if A.edge x y z
    then proj (A.sz z) (fun t => f x t * (g y t).val)
    else 0

namespace Drum

variable {R I : Type}

abbrev X (A : Problem ι) (R I : Type) (k : ℕ) := R → I → A.X → Bits k
abbrev Y (A : Problem ι) (R : Type) := R → A.Y → Dig
abbrev Z (A : Problem ι) (R I : Type) (k : ℕ) := R → I → A.Z → Bits k

/-- Gate with `R` shards and `I` horizontal repeats. -/
def output (A : Problem ι) (f : E.Ω → X A R I k) (g : E.Ω → Y A R) :
    E.Ω → Z A R I k :=
  fun t r i z => A.slot (fun x s => f s r i x) (fun y s => g s r y) z t

def xCap (E : Studio ι) (A : Problem ι) (R I : Type) (k : ℕ) : ℝ :=
  Nat.card R * Nat.card I * k * Real.log 2 * (∑ᶠ x, (A.sx x).mass) * (E.D / E.Z)

def yCap (E : Studio ι) (A : Problem ι) (R : Type) : ℝ :=
  Nat.card R * Real.log 2 * (∑ᶠ y, (A.sy y).mass) * (E.D / E.Z)

/-- Range narrowed for the last step (through the given values of `a,b`). -/
structure Ready (A : Problem ι) (k : ℕ) (a b M claim : ℝ) : Prop where
  cert : ACT.Activates A M claim ∨ Hop.Activates A M claim
  range : A.Range a b
  a_pos : 0 < a
  a_le : a ≤ b
  b_le : b ≤ 1/2
  narrow : (b-a)*(2*k) ≤ 1
  k_pos : 0 < k

/-- Output entropy lower bound before leakage. -/
def val (E : Studio ι) (R I : Type) (k : ℕ) (a b claim : ℝ) : ℝ :=
  (1 - (b-a)*(2*k)) * (Nat.card R * Nat.card I * k * claim) * (E.D / E.Z)

end Drum

open Drum

/-- Activation inequality to hold on the studios obtained from
the chosen pressure arena. -/
structure Spirit (E : Studio ι) : Prop where
  lower {A : Problem ι} {k : ℕ} {a b M claim : ℝ} {R I : Type} [Finite R] [Finite I]
    {τ : E.lex.Trace} {G : Exact E.Ω}
    {f : E.Ω → X A R I k} {g : E.Ω → Y A R} :
    Drum.Ready A k a b M claim →
    Nat.card I * k ≤ M →
    τ.Good G →
    τ.Live G f →
    τ.Live G g →
    (∀ r i x, Typed (A.sx x) (fun t => f t r i x)) →
    (∀ r y, Typed (A.sy y) (fun t => g t r y)) →
    Drum.val E R I k a b claim ≤ τ.H G (output A f g) +
      (2*k + 1/a) * (xCap E A R I k + yCap E A R - τ.H G (fun t => (f t, g t)))

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Leak_Roll -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Roll
variable {k : ℕ}

def read (x : Bits k) (j : Fin k) : Dig :=
  finFunctionFinEquiv.symm ⟨x.val,x.val_lt⟩ j

lemma sum_read (x : Bits k) :
    ∑ j, ((read x j).val : Bits k) * 2 ^ j.val = x := by
  convert congrArg (fun n : ℕ => (n : Bits k)) (finFunctionFinEquiv_apply
    (finFunctionFinEquiv.symm (⟨x.val,x.val_lt⟩ : Fin (2^k)))).symm using 1
  · push_cast; rfl
  · simp

lemma ext {x y : Bits k} (h : ∀ j, read x j = read y j) : x = y := by
  rw [← sum_read x, ← sum_read y]
  simp_rw [h]

lemma vanish {n : ℕ} (e : k ≤ n) : (2 : Bits k)^n = 0 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_zero_iff (2^n) (2^k)).mpr (pow_dvd_pow 2 e)

lemma two_dies : (2 : Bits k)^(k-1) + (2 : Bits k)^(k-1) = 0 := by
  rw [← mul_two, ← pow_succ]
  exact vanish (by omega)

lemma cases (x : Dig) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl

def lift (_j : Fin k) : Dig →+ Bits k where
  toFun x := (x.val : Bits k) * 2^(k-1)
  map_zero' := by simp
  map_add' x y := by
    rcases cases x with rfl|rfl
    · simp
    rcases cases y with rfl|rfl
    · simp
    change (↑(0:ℕ):Bits k) * _ = (↑(1:ℕ):Bits k) * _ + (↑(1:ℕ):Bits k) * _
    simp [two_dies (k := k)]

lemma inj (j : Fin k) : Function.Injective (lift j) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  rcases cases x with rfl|rfl
  · rfl
  change (↑(1:ℕ):Bits k) * _ = _ at e
  rw [Nat.cast_one, one_mul] at e
  have := j.pos
  have : (2:ℕ)^(k-1) < 2^k := pow_lt_pow_right₀ (by decide) (by omega)
  exact (this.not_ge (Nat.le_of_dvd (by positivity)
    ((ZMod.natCast_eq_zero_iff ..).mp (by push_cast;exact e)))).elim

lemma link (j : Fin k) (x y : Dig) :
    lift j (x*y) = lift j x * y.val := by
  rcases cases y with rfl|rfl
  · simp
  rw [mul_one,show (1:Dig).val=1 from rfl,Nat.cast_one,mul_one]

def scale (j : Fin k) : Bits k := 2^(k-1-j.val)

def low (j : Fin k) (x : Bits k) : Bits k :=
  ∑ i, if i < j then ((read x i).val : Bits k) * 2 ^ i.val * scale j else 0

/-- Shift to move digit `j` to the high bit. Isolate the corresponding
embedded Dig term, plus `low` (which doesn't depend on the bit). -/
lemma peel (j : Fin k) (x : Bits k) :
    scale j * x = low j x + lift j (read x j) := by
  nth_rw 1 [mul_comm, ← sum_read x]

  rw [Finset.sum_mul,low,
    show lift j (read x j) = ∑ i, if i = j then lift j (read x j) else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases lt_trichotomy i j with l|rfl|l
  · rw [ite_eq_left l,ite_eq_right l.ne,add_zero]
  · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl,zero_add,scale,mul_assoc,
      ← pow_add,show i.val+_ = k-1 by omega]
    rfl
  · rw [ite_eq_right (not_lt.mpr l.le),ite_eq_right l.ne',zero_add,scale,mul_assoc,
      ← pow_add,vanish (by omega),mul_zero]

end Roll
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Product -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

variable {m : ℕ} [NeZero m]
variable {k l j : Sector ι}
variable {x y z : E.Ω → ZMod m}

lemma Realm.Holds.product {a b c : Temp ι} {R : Realm E}
    (h : R.Holds x a) (s : R.Holds y b) (tx : Typed k x) (ty : Typed l y)
    (eq : ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ j.cone → (p+q) none = 1 →
      ∀ t, c t (p+q) ≤ a t p + b t q) :
    R.Holds (proj j (x*y)) c := by
  choose f left right high using fun t =>
    balance (fun p hp q hq r e => eq p hp q hq r e t)
  have m := tx.color.mul ty.color
  exact (proj_holds j m ((h.move tx left).mul (s.move ty right))).move (proj_typed j m) high

lemma Realm.Holds.product_vert {a b c : ℝ} {R : Realm E}
    (h : R.Held x a) (s : R.Held y b) (tx : Typed k x) (ty : Typed l y)
    (eq : ∀ p ∈ k.cone, ∀ q ∈ l.cone, p+q ∈ j.cone → (p+q) none = 1 →
      c ≤ a * p none + b * q none) :
    R.Held (proj j (x*y)) c :=
  h.product s tx ty fun p hp q hq r e t => by
    simpa only [vert, smul_apply, coord_apply, e, smul_eq_mul,mul_one]
      using eq p hp q hq r e

lemma Black.product (h : Black x) (tx : Colorful x) (ty : Typed l y)
    (dis : Disjoint (l : Set (Slope ι)) (j : Set (Slope ι))) :
    Black (proj j (x*y)) := by
  intro R c
  choose f low high using fun t => across dis (vert t t) (c t)
  have m := tx.mul ty.color
  exact (proj_holds j m ((h R f).mul ((R.ground y).move ty low))).move (proj_typed j m) high

lemma Agree.product (h : Agree x z) (tx : Colorful x) (tz : Colorful z) (ty : Typed l y)
    (dis : Disjoint (l : Set (Slope ι)) (j : Set (Slope ι))) :
    Agree (proj j (x*y)) (proj j (z*y)) := by
  apply (proj_sub j (tx.mul ty.color) (tz.mul ty.color)).black
  rw [← sub_mul]
  exact Black.product h (tx.sub tz) ty dis

lemma product_missing (tx : Typed k x) (ty : Typed l y)
    (h : ∀ p ∈ interior k.cone, ∀ q ∈ interior l.cone,
      p+q ∈ interior j.cone → (p+q) none = 1 → False) :
    Black (proj j (x*y)) := by
  apply proj_orthogonal
    ((tx.mono (hull_left ..)).mul (ty.mono (hull_right ..)))
  rw [Set.disjoint_left]
  intro r m n
  obtain ⟨p,hp,q,hq,e⟩ := hull_interior ((Sector.dir_mem_interior_cone r).mpr m)
  exact h p hp q hq (e.symm ▸ (Sector.dir_mem_interior_cone r).mpr n) (by rw [e,dir_none])

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Crossing -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

variable {m : ℕ} [NeZero m]
variable {k l j : Sector ι}
variable {x y z : E.Ω → ZMod m}

open Set

variable {I : Type} {S : Finset I} {R : I → Sector ι}

def Apart (S : Finset I) (R : I → Sector ι) : Prop :=
  ∀ i ∈ S, ∀ h ∈ S, i ≠ h →
    Disjoint (interior (R i : Set (Slope ι))) (interior (R h : Set (Slope ι)))

private lemma expansion (tx : Typed k x) (apart : Apart S R)
    (f : (E.Ω → ZMod m) → E.Ω → ZMod m)
    (add : ∀ x y, Colorful x → Colorful y → Agree (f (x+y)) (f x + f y))
    (congr : ∀ x y, Colorful x → Colorful y → Agree x y → Agree (f x) (f y))
    (zero : ∀ x, Colorful x → Black x → Black (f x))
    (kill : ∀ j ≤ k, (∀ i ∈ S, Disjoint (interior j.cone) (R i).cone) →
      ∀ y, Typed j y → Black (f y)) :
    Agree (f x) (∑ i ∈ S, f (proj (R i) x)) := by
  refine tx.refine R S (fun x => Agree (f x) (∑ i ∈ S, f (proj (R i) x))) ?_ ?_
  · intro x y z tx ty tz e hy hz
    refine ((congr _ _ tx (ty.add tz) e).trans (add _ _ ty tz)).trans ?_
    refine ((hy.add hz).trans (.of_eq Finset.sum_add_distrib.symm)).trans ?_
    apply Agree.sum
    intro i _
    have py := (proj_typed (R i) ty).color
    have pz := (proj_typed (R i) tz).color
    exact ((congr _ _ (proj_typed _ tx).color (py.add pz)
      ((proj_agree _ tx (ty.add tz) e).trans (proj_add _ ty tz))).trans
      (add _ _ py pz)).symm
  intro j jk face y ty
  classical
  by_cases in_ : ∃ i ∈ S, j ≤ R i
  · obtain ⟨i,mi,e⟩ := in_
    refine (Agree.of_eq (show f y = ∑ h ∈ S, if h = i then f y else 0 by simp [mi])).trans ?_
    apply Agree.sum
    intro h mh
    split
    next eq =>
      subst h
      exact congr _ _ ty.color (proj_typed _ ty.color).color
        (proj_of_typed (ty.mono e)).symm
    next ne =>
      exact (agree_zero.mpr (zero _ (proj_typed _ ty.color).color
        (proj_orthogonal (ty.mono e) (apart i mi h mh (Ne.symm ne))))).symm
  · have d := fun i m => (face i m).resolve_left (fun h => in_ ⟨i,m,h⟩)
    refine (agree_zero.mpr (kill j jk d y ty)).trans (Agree.symm ?_)
    simpa only [Finset.sum_const_zero] using
      Agree.sum (s := S) (x := fun i => f (proj (R i) y)) (y := fun _ => 0)
        (fun i m => agree_zero.mpr (zero _ (proj_typed _ ty.color).color
          (proj_orthogonal ty (slope_disjoint ((d i m).mono_right interior_subset)))))

lemma proj_cover (tx : Typed k x) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, p ∈ interior j.cone → p none = 1 →
      ∃ i ∈ S, p ∈ (R i).cone) :
    Agree (proj j x) (∑ i ∈ S, proj j (proj (R i) x)) := by
  refine expansion tx apart (proj j) (fun _ _ => proj_add j)
    (fun _ _ => proj_agree j) (fun _ => proj_black j) ?_
  intro l lk outside y ty
  apply proj_orthogonal ty
  rw [Set.disjoint_left]
  intro s m n
  obtain ⟨i,mi,h⟩ := cover (dir s) (by simpa using interior_mono lk m) (by simpa) rfl
  exact Set.disjoint_left.mp (outside i mi) ((Sector.dir_mem_interior_cone _).mpr m) h

lemma proj_nested (h : Colorful x) (e : k ≤ l) :
    Agree (proj k (proj l x)) (proj k x) := by
  have a : Apart {()} (fun _ => l) := by simp [Apart]
  simpa only [Finset.sum_singleton] using
    (proj_cover (j := k) h.start a
      (fun _ _ m _ => ⟨(),by simp,Sector.cone_mono e (interior_subset m)⟩)).symm

lemma resolution (tx : Typed k x) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, p none = 1 → ∃ i ∈ S, p ∈ (R i).cone) :
    Agree x (∑ i ∈ S, proj (R i) x) := by
  refine expansion tx apart id (fun _ _ _ _ => .refl _) (fun _ _ _ _ => id)
    (fun _ _ => id) ?_
  intro l lk outside y ty
  obtain ⟨s,m⟩ := l.solid
  have n : dir s ∈ interior l.cone := (Sector.dir_mem_interior_cone _).mpr m
  obtain ⟨i,mi,h⟩ := cover _ (interior_mono (Sector.cone_mono lk) n) rfl
  exact (Set.disjoint_left.mp (outside i mi) n h).elim

lemma product_cover (tx : Typed k x) (ty : Typed l y)
    (dis : Disjoint (l : Set (Slope ι)) (j : Set (Slope ι))) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, ∀ q ∈ interior l.cone,
      p+q ∈ interior j.cone → (p+q) none = 1 → ∃ i ∈ S, p ∈ (R i).cone) :
    Agree (proj j (x*y)) (∑ i ∈ S, proj j (proj (R i) x * y)) := by
  refine expansion tx apart (fun x => proj j (x*y)) ?_
    (fun _ _ m n e => e.product m n ty dis)
    (fun _ m b => b.product m ty dis) ?_
  · intro _ _ m n
    rw [add_mul]
    exact proj_add _ (m.mul ty.color) (n.mul ty.color)
  intro t tk outside z tz
  apply product_missing tz ty
  intro p mp q mq n e
  obtain ⟨i,mi,h⟩ := cover p (interior_mono (Sector.cone_mono tk) mp) q mq n e
  exact Set.disjoint_left.mp (outside i mi) mp h

lemma triple_cover {t : Sector ι} (tx : Typed k x) (ty : Typed l y) (tz : Typed t z)
    (dis : Disjoint (t : Set (Slope ι)) (j : Set (Slope ι))) (apart : Apart S R)
    (cover : ∀ p ∈ interior k.cone, ∀ q ∈ interior l.cone, ∀ r ∈ interior t.cone,
      p+q+r ∈ interior j.cone → (p+q+r) none = 1 → ∃ i ∈ S, p+q ∈ (R i).cone) :
    Agree (proj j (x*y*z)) (∑ i ∈ S, proj j (proj (R i) (x*y) * z)) := by
  apply product_cover ((tx.mono (hull_left ..)).mul (ty.mono (hull_right ..))) tz dis apart
  intro s ms
  obtain ⟨p,hp,q,hq,rfl⟩ := hull_interior ms
  exact cover p hp q hq

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Core -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG
/-!
Navigation:
* `Studio`: bundles Kit, Wind chart, units. `E.lex` LEX environment.
* `Hue a d k x`: type on ordinary station. `.capacity`.
  `Typed k x`: type on LEX signal space `E.Ω`. `Hue.seat`, `Typed.perm`.
* `Realm E`: context for free deductions. `R.Held x d`: signal held at depth.
  `R.Has X`: exact test held.
  `Black` and `Agree`: transparency and agreement in this calculus.
* `may`: soundness, free vertical tapping in LEX (`τ.May`).
* `proj k x`: sector projection, any positive integer modulus.
  `Colorful x`: typed on some sector. `Typed.color`.
  `proj_typed`, `proj_on`, `proj_holds`, `proj_perm`.
  `proj_agree`, `proj_sum`, `proj_map`, `proj_of_typed`,
  `proj_orthogonal`, `proj_nested`.
* `Realm.Holds.product_vert`: propagate depths, forward certificate.
  `Agree.product`, `product_missing`.
* Partition rules: `resolution`, `proj_cover`, `product_cover`, `triple_cover`.
-/

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Relay_Apart -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set ANG

variable {ι : Type} [Fintype ι]

private def SplitOn (f : Face ι) (j : Sector ι) :=
  j.carrier ⊆ side f ∨ j.carrier ⊆ side (-f)

private lemma mesh_tiles (k : Sector ι) (D : Finset (Face ι)) :
    ∃ S : Finset (Sector ι), Apart S id ∧
      (∀ p ∈ k.cone, ∃ j ∈ S, p ∈ j.cone) ∧
      ∀ j ∈ S, j ≤ k ∧ ∀ f ∈ D, SplitOn f j := by
  induction D using Finset.cons_induction generalizing k with
  | empty =>
    exact ⟨{k}, by simp [Apart], by simp, by simp⟩
  | cons f D nf ih =>
    by_cases a : SplitOn f k
    · obtain ⟨T,h,c,t⟩ := ih k
      refine ⟨T,h,c,fun j m => ⟨(t j m).1, ?_⟩⟩
      rw [Finset.forall_mem_cons]
      exact ⟨a.imp (fun u _ hx => u ((t j m).1 hx)) (fun u _ hx => u ((t j m).1 hx)), (t j m).2⟩
    obtain ⟨s⟩ : Nonempty (Split k f) := by
      cases slice k f with
      | all h => exact False.elim (a (.inl h))
      | none _ h => exact False.elim (a (.inr h))
      | split s => exact ⟨s⟩
    obtain ⟨L,al,cl,hl⟩ := ih s.l
    obtain ⟨R,ar,cr,hr⟩ := ih s.r
    refine ⟨L ∪ R, ?_, ?_, ?_⟩
    · have d : Disjoint (interior s.l.cone) (interior s.r.cone) :=
        Set.disjoint_left.mpr fun p hp hq => (side_strict s.ne s.low hp).not_ge
          (by simpa using side_cone s.high (interior_subset hq))
      intro i m j n h
      rcases Finset.mem_union.mp m with ml|mr <;> rcases Finset.mem_union.mp n with nl|nr
      · exact al i ml j nl h
      · exact (slope_disjoint d).mono (interior_mono (hl i ml).1) (interior_mono (hr j nr).1)
      · exact (slope_disjoint d.symm).mono (interior_mono (hr i mr).1) (interior_mono (hl j nl).1)
      · exact ar i mr j nr h
    · rintro _ ⟨r,hr,x,hx,rfl⟩
      rcases le_total (f (dir x)) 0 with lt|ge
      · obtain ⟨j,m,n⟩ := cl _ ⟨r,hr,x,s.left.symm.subset ⟨hx,lt⟩,rfl⟩
        exact ⟨j,Finset.mem_union_left _ m,n⟩
      · obtain ⟨j,m,n⟩ := cr _ ⟨r,hr,x,s.right.symm.subset ⟨hx,(mem_side_neg _).mpr ge⟩,rfl⟩
        exact ⟨j,Finset.mem_union_right _ m,n⟩
    · intro j m
      rw [Finset.forall_mem_cons]
      rcases Finset.mem_union.mp m with n|n
      · exact ⟨(hl j n).1.trans s.l_le,.inl (fun _ h => s.low ((hl j n).1 h)),(hl j n).2⟩
      · exact ⟨(hr j n).1.trans s.r_le,.inr (fun _ h => s.high ((hr j n).1 h)),(hr j n).2⟩

/-- Arrange by faces so mesh pieces are inside or outside (up to boundary). -/
lemma mesh_sector (k : Sector ι) {Z : Type} [Finite Z] (L : Z → Sector ι) :
    ∃ S : Finset (Sector ι), Apart S id ∧
      (∀ p ∈ k.cone, ∃ j ∈ S, p ∈ j.cone) ∧
      ∀ j ∈ S, ∀ z, Facing j (L z) := by
  let := Fintype.ofFinite Z
  obtain ⟨S,h,c,t⟩ := mesh_tiles k (Finset.univ.biUnion fun z => (L z).faces)
  refine ⟨S,h,c,fun j m z => or_iff_not_imp_right.mpr fun e => ?_⟩
  obtain ⟨p,hp,hq⟩ := Set.not_disjoint_iff.mp e
  refine fun x hx => Sector.mem_iff_faces.mpr fun f n => ?_
  rcases (t j m).2 f (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,n⟩) with l|r
  · exact l hx
  have ne : f ≠ 0 := by rintro rfl; simp at n
  exact False.elim ((side_strict (neg_ne_zero.mpr ne) r hp).not_ge
    (by simpa using Sector.facets_le hq _ n))

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Relay_Ping -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

open ANG hiding tap
namespace Ping

variable {f : A.Wire → E.Ω → ZMod 2}

def Typed (f : A.Wire → E.Ω → ZMod 2) := ∀ i, ANG.Typed (A.color i) (f i)

/-- Input tuple. -/
def wire (f : A.Wire → E.Ω → ZMod 2) (u : E.Ω) := fun i => f i u

def sum (f : A.Wire → E.Ω → ZMod 2) (z : A.Z) :=
  ∑ᶠ x, ∑ᶠ y, if A.edge x y z
    then proj (A.sz z) (f (.inl x) * f (.inr y))
    else 0

/-- Binary output tuple. -/
def gate (f : A.Wire → E.Ω → ZMod 2) (u : E.Ω) := fun z => sum f z u

variable [Fintype A.X] [Fintype A.Y]

/-- Raw (no projection) output associated with a probe. -/
def call (B : Beacon A E.a) (f : A.Wire → E.Ω → ZMod 2) (j) :=
  chord (B.joins j) f

lemma Typed.color (h : Typed f) (j) : Colorful (call B f j) :=
  .sum fun _ _ => (h _).color.mul (h _).color

lemma held {R : Realm E} {p} (h : R.Holds (wire f) p) (j) : R.Holds (call B f j) p :=
  .sum fun pair _ => (h.map (· pair.1)).mul (h.map (· pair.2))

/-- The raw bit for a probe projects to the relevant output wires. -/
lemma agrees (g : B.Good) (h : Typed f) (j) (z) (eq : B.G.gz z = B.point j) :
    Agree (proj (A.sz z) (call B f j)) (sum f z) := by
  refine (proj_sum _ (fun pair _ => (h pair.1).color.mul (h pair.2).color)).trans (.of_eq ?_)
  rw [pairs, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Beacon.joins,g.edge,Grouping.mark,Sum.map_inl,Sum.map_inr,
    Grouping.parses,ite_false, Finset.sum_const_zero,add_zero,zero_add]
  simp only [sum, finsum_eq_sum_of_fintype, g.groups _ _ z,eq]
  simp
  rfl

end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Relay_Return -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

open ANG hiding tap
namespace Ping

variable {f : A.Wire → E.Ω → ZMod 2}

open Beacon
variable [Fintype A.X] [Fintype A.Y]

def back (B : Beacon A E.a) (f : A.Wire → E.Ω → ZMod 2) : Exact E.Ω :=
  ∑ i, tap (f i) (B.depth i / E.D)

variable (g : B.Good) (h : Typed f)
include g h

/-- Split the raw bit for each probe into angular pieces.
Inside pieces by projecting an output again, exterior pieces on `S`.
Crucially we read, literally, raw minus exterior (by agreement). -/
private lemma angle (j : B.F.Entry) :
    ∃ S : Finset (Sector ι),
      (∀ k ∈ S, Disjoint (interior k.cone) {p | B.G.CoverZ (B.point j) p}) ∧
      ∀ R : Realm E, ∀ p, R.Holds (gate f) p →
        R.Holds (call B f j - ∑ k ∈ S, proj k (call B f j)) p := by
  have col := h.color (B := B) j
  obtain ⟨T,apart,covers,faces⟩ := mesh_sector (origin (call B f j)) A.sz
  have exp : Agree (call B f j) (∑ k ∈ T, proj k (call B f j)) :=
    resolution col.start apart (fun p hp _ => covers p (interior_subset hp))
  let fits (k : Sector ι) := ∃ z, B.G.gz z = B.point j ∧ k ≤ A.sz z
  refine ⟨{k ∈ T | ¬ fits k},?_,?_⟩
  · intro k m
    obtain ⟨m,n⟩ := Finset.mem_filter.mp m
    rw [Set.disjoint_left]
    rintro p hp ⟨z,eq,hz⟩
    exact Set.disjoint_left.mp ((faces k m z).resolve_left (fun l => n ⟨z,eq,l⟩)) hp hz
  · intro R p t
    apply (exp.sub (.refl _)).symm.holds
    rw [← Finset.sum_filter_add_sum_filter_not T fits,add_sub_cancel_right]
    refine .sum fun k m => ?_
    obtain ⟨-,z,eq,l⟩ := Finset.mem_filter.mp m
    exact (proj_nested col l).holds (proj_holds _ (proj_typed _ col).color
      ((agrees g h j z eq).symm.holds (t.map (· z))))

/-- Read raw-minus-exterior bits from gate taps; also, exterior itself
can be read at zero from inputs. Therefore use bid transfer. -/
lemma answer {v : FinEmb E.K two} (radar : ∀ C : B.Coast, Radar E.C v C)
    {τ : E.lex.Trace} {x : ℝ}
    (b : τ.Bid (mode v) (widen (tap (wire f) + tap (gate f) (beat / E.D))) x) :
    τ.Bid (mode v) (widen (back B f)) (x - (B.J.credit-B.toll)/E.Z) := by
  choose S d l using angle g h
  let C : B.Coast := ⟨S,d⟩
  let P : Cabin C E.Ω := ⟨f,fun j k => proj k (call B f j)⟩
  have ok : P.Legal
    | .inl i => h i
    | .inr q => proj_typed q.2 (h.color (B := B) q.1)
  have pick : τ.May (P.shore + P.near) (tap (wire f) + tap (gate f) (beat/E.D)) := by
    apply ANG.may
    intro R
    simp only [Cabin.shore,Cabin.near,tap,Realm.has_add,Realm.has_sum,Realm.has_tap]
    rintro ⟨w,t⟩
    constructor
    · rintro (i|q) -
      · exact w.map (· i)
      · change R.Holds (ANG.proj q.2 (call B f q.1)) (vert 0)
        exact proj_holds (b := R) (p := vert 0) (x := call B f q.1) q.2
          (Typed.color (B := B) h q.1) (Ping.held (p := vert 0) (B := B) (f := f) w q.1)
    · intro j _
      change R.Held (call B f j - ∑ k : S j, proj k (call B f j)) _
      rw [← Finset.attach_eq_univ, Finset.sum_attach _ (fun k => ANG.proj k (call B f j))]
      exact l j R _ t
  exact (Cabin.relay (radar C) ok ((b.freeW pick le_rfl).down Test.snd_le)).down
    (Test.widen_mono (show P.far ≤ _ from Test.snd_le))

end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Relay_Crowd -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

open ANG hiding tap
namespace Ping

variable {f : A.Wire → E.Ω → ZMod 2}

def cap (E : Studio ι) (A : Problem ι) :=
  ∑ᶠ i, (A.color i).mass * Real.log 2 * (E.D / E.Z)

def posts (E : Studio ι) (A : Problem ι) (i : A.Wire) :=
  sectorStation E.C E.a (A.color i) (ZMod 2)

lemma rate (E : Studio ι) (i : A.Wire) :
    E.lex.rate (posts E A i) =
      (A.color i).mass * Real.log 2 * (E.D / E.Z) := by
  rw [LEX.Env.rate, posts, fresh_e]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- Fresh system of sector bits. -/
abbrev Crowd (E : Studio ι) (A : Problem ι) := E.lex.Batch (posts E A)

lemma crowd (A : Problem ι) (s : Finset E.lex.Root) :
    ∃ P : Crowd E A, Disjoint s P.roots :=
  Batch.exists_fresh _ _

lemma Typed.on (h : Typed f) {s : Set E.lex.Root} (near : On s (wire f)) :
    On s (gate f) := by
  apply On.pi
  intro z
  change On s (sum f z)
  unfold sum
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  simp only [finsum_eq_sum_of_fintype]
  have add {x y : E.Ω → ZMod 2} (i : On s x) (j : On s y) :
      On s (x+y) := i.map₂ j (· + ·)
  refine Finset.sum_induction _ _ (fun _ _ => add) (.const 0) fun x _ =>
    Finset.sum_induction _ _ (fun _ _ => add) (.const 0) fun y _ => ?_
  split
  · exact proj_on _ ((h _).color.mul (h _).color)
      (near.map (fun u => u (.inl x) * u (.inr y)))
  · exact .const 0

open Trace

variable (P : Crowd E A)

def crew (i : A.Wire) := (P.seat i).sym

lemma typed : Typed (crew P) := fun i =>
  Hue.seat (E := E) (P.seat i) (fresh_hue _ _ _ _)

lemma gate_live (τ : E.lex.Trace) (d) : τ.Live (tap P.sym d) (gate (crew P)) :=
  (τ.live_on ((typed P).on P.on_roots) d).up (P.to_roots _)

/-- Binary output entropy, with fresh inputs for foot. -/
def activation : ℝ := (start P.roots).H (tap P.sym) (gate (crew P))

lemma base (d : ℝ) : (start P.roots).p (tap P.sym d) = d * cap E A := by
  let := Fintype.ofFinite A.Wire
  refine ((P.good d).cold.q_congr (P.from_roots d) (P.to_roots d)).trans ?_
  simpa [P.sum_rate,rate,cap,finsum_eq_sum_of_fintype] using price_roots P.roots d none

def high (d ρ : ℝ) : Exact E.Ω :=
  tap P.sym d + tap (gate (crew P)) (d + ρ)

lemma high_good (d ρ : ℝ) : (start P.roots).Good (high P d ρ) :=
  (P.good d).tap (gate_live P _ _) _

lemma price_zero (ρ) (pos : 0 ≤ ρ) :
    (start P.roots).p (high P 0 ρ) = ρ * activation P := by
  rw [high, zero_add]
  exact (P.good 0).H_at (gate_live P _ _) pos

/-- With input and output taps together, lower bound of input cost plus
cost of output bump: stitch with offset `-d`. -/
lemma high_bound (d ρ) (pos : 0 ≤ ρ) :
    d * cap E A + ρ * activation P ≤ (start P.roots).p (high P d ρ) := by
  rw [← price_zero P ρ pos, ← le_neg_add_iff_add_le, ← neg_mul, ← base]
  refine Bid.cold ?_ (high_good ..)
  let t := start P.roots
  have y := (gate_live P t (-d)).at_depth (-d)
  exact ((P.good (-d)).bid.free y le_rfl).stitch (high_good P d ρ).bid
    (.add (.tap _ _ Test.fst_le Test.fst_le (by linarith))
      (.tap _ _ Test.snd_le Test.snd_le (by linarith)))

open Beacon

/-- Reading binary outputs covers the credit: by relay, a bid too low would
give too cheap a reading of fresh inputs. -/
lemma credit [Fintype A.X] [Fintype A.Y] (g : B.Good)
    {v : FinEmb E.K two} (radar : ∀ C : B.Coast, Radar E.C v C) :
    B.J.credit / E.Z ≤ beat / E.D * activation P := by
  let ρ := beat / E.D
  have start_bid : (start P.roots).Bid (mode v)
      (widen (tap P.sym + tap (gate (crew P)) ρ)) (ρ * activation P) := by
    have h := high_good P 0 ρ
    have b := (h.bidW (mode v)).mono (h.cold_bound (mode v))
    rw [price_zero P ρ (div_pos beat_pos E.D_pos).le,high,zero_add] at b
    exact b
  let t (i) := B.depth i / E.D
  have price : (start P.roots).q (mode v) (widen (back B (crew P))) = B.toll / E.Z := by
    refine (P.price_taps t _).trans ?_
    rw [toll,Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [rate]
    have ep := E.D_pos
    unfold t
    field_simp
  have k := (answer g (typed P) radar start_bid).bound ((P.taps_good t).valid _)
  rw [price,sub_div] at k
  exact (show _ ≤ ρ * activation P by linarith only [k])

end Ping
end OAI.NumberTheory.EllipticRank.Apex

namespace OAI.NumberTheory.EllipticRank.Apex
open ANG Ping

variable {ι : Type} [Fintype ι]

/-- Activation inequality for binary fresh crowds. -/
def Call (E : Studio ι) :=
  ∀ {A : Problem ι} (P : Crowd E A) {x}, Light A x → x * (E.D / E.Z) ≤ activation P

end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Drum_Copy -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

/-- Can pay to increase tap depth at the given rate. -/
structure Cheap {F : Env} {A : Type} (f : F.Ω → A) (cap : ℝ) : Prop where
  climb (τ : F.Trace) {a b} : a ≤ b → τ.May (tap f b) (tap f a) ((b-a)*cap)

namespace Cheap
variable {F : Env} {A B : Type} {f : F.Ω → A} {cap : ℝ}

lemma unit (h : Cheap f cap) (τ : F.Trace) : τ.May (tap f 1) (tap f) cap := by
  simpa using h.climb τ zero_le_one

lemma H {τ : F.Trace} {X : Exact F.Ω}
    (h : Cheap f cap) (g : τ.Good X) (l : τ.Live X f) : τ.H X f ≤ cap :=
  g.H_cap l (by simpa using (h.unit τ).trans (l.may 0))

lemma mono (h : Cheap f cap) {p} (l : cap ≤ p) : Cheap f p :=
  ⟨fun τ _ _ e => (h.climb τ e).mono (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr e))⟩

lemma reflect {p : A → B} (hinj : Function.Injective p)
    (h : Cheap (p ∘ f) cap) : Cheap f cap where
  climb τ _ _ l :=
    ((h.climb τ l).up (Test.exact_le.mpr fun _ _ a => congrArg p (a.eq le_rfl))).down
      (Test.exact_le.mpr fun _ _ a => hinj (a.eq le_rfl))

variable {I : Type} {V : I → Type} {g : F.Ω → ∀ i, V i}

lemma pi' [Fintype I] {c : I → ℝ} (h : ∀ i, Cheap (fun x => g x i) (c i)) :
    Cheap g (∑ i, c i) where
  climb τ a b l := by
    rw [Finset.mul_sum]
    refine May.down (May.sum fun i _ => ((h i).climb τ l).up
      (Test.exact_le.mpr fun _ _ k => congrFun (k.eq le_rfl) i)) ?_
    exact Test.exact_le.mpr fun _ _ k => funext fun i =>
      k.eq (Test.le_total (fun j => tap (fun x => g x j) b) i)

lemma pi [Finite I] {c : I → ℝ} (h : ∀ i, Cheap (fun x => g x i) (c i)) :
    Cheap g (∑ᶠ i, c i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact pi' h

/-- Typed signals are cheap at the sector capacity rate. -/
lemma typed {x : E.Ω → A} [Finite A] {k : Sector ι} (h : Typed k x) :
    Cheap x (k.mass * Real.log (Nat.card A) * (E.D / E.Z)) where
  climb τ _ _ le := by
    refine May.cap τ ?_ le
    filter_upwards [h.hue] with c hc
    apply mul_le_mul_of_nonneg_right _ (div_pos E.D_pos E.Z_pos).le
    rw [Kit.ent_eq]
    refine hc.capacity.trans (mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg)
    exact Real.log_le_log (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective)
end Cheap
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Drum_Space -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

/-- Full rate (given cap target) and zero height. -/
structure OpenAir (E : Studio ι) {A : Type} (x : Station E.C A) (cap : ℝ) : Prop where
  rate : E.lex.rate x = cap
  height : x.ready.ht = 0

def piAir {F : Studio ι} {I : Type} [Finite I] {A : I → Type} (x : ∀ i, Station F.C (A i)) :
    Station F.C (∀ i, A i) :=
  letI := Fintype.ofFinite I; piSt x

namespace OpenAir

lemma pi {I : Type} [Finite I] {A : I → Type} {x : ∀ i, Station E.C (A i)} {c : I → ℝ}
    (h : ∀ i, OpenAir E (x i) (c i)) :
    OpenAir E (piAir (F := E) x) (∑ᶠ i, c i) where
  rate := by
    let := Fintype.ofFinite I
    simp_rw [finsum_eq_sum_of_fintype, ← fun i => (h i).rate, Env.rate]
    rw [← Finset.sum_mul]
    congr 1
    exact Reel.H_tuple (fun i => (x i).ready.roll) fun _ => id
  height := by
    let := Fintype.ofFinite I
    refine le_antisymm ((Reel.ht_pi (fun i => (x i).ready)).trans ?_) (Reel.Ready.ht_nonneg _)
    exact (Finset.sum_eq_zero (fun i _ => (h i).height)).le

lemma sector (k : Sector ι) (A : Type) [Finite A] [Nonempty A] :
    OpenAir E (sectorStation E.C E.a k A) (k.mass * Real.log (Nat.card A) * (E.D / E.Z)) where
  rate := by rw [Env.rate,fresh_e]
  height := fresh_ht ..

end OpenAir

lemma hueAir {I : Type} [Finite I] {A : I → Type} {x : ∀ i, Station E.C (A i)}
    {k : Sector ι} {B : Type} (i : I) (f : A i → B) (h : Hue E.a (x i) k f) :
    Hue E.a (piAir (F := E) x) k (fun z => f (z i)) :=
  letI := Fintype.ofFinite I; (hue_pi ..).mpr h

end OAI.NumberTheory.EllipticRank.Gate
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable (E) (A : Problem ι) (R I : Type) (k : ℕ)

section Fresh
variable [Finite R] [Finite I]

/-- Input pad source. -/
def xPad : Station E.C (X A R I k) :=
  piAir (F := E) fun _ => piAir (F := E) fun _ => piAir (F := E) fun x =>
    sectorStation E.C E.a (A.sx x) (Bits k)

def fuel : Station E.C (Y A R) :=
  piAir (F := E) fun _ => piAir (F := E) fun y => sectorStation E.C E.a (A.sy y) Dig

lemma xPad_hue (r i x) : Hue E.a (xPad E A R I k) (A.sx x) (fun f => f r i x) :=
  by
    unfold xPad
    refine hueAir (A := fun _ => I → A.X → Bits k) r (fun f => f i x) ?_
    refine hueAir (A := fun _ => A.X → Bits k) i (fun g => g x) ?_
    exact hueAir x id (fresh_hue _ _ _ _)

lemma fuel_hue (r y) : Hue E.a (fuel E A R) (A.sy y) (fun g => g r y) :=
  by
    unfold fuel
    refine hueAir (A := fun _ => A.Y → Dig) r (fun g => g y) ?_
    exact hueAir y id (fresh_hue _ _ _ _)

lemma xCap_sum :
    xCap E A R I k =
      ∑ᶠ _ : R, ∑ᶠ _ : I, ∑ᶠ x, (A.sx x).mass * Real.log (Nat.card (Bits k)) * (E.D / E.Z) := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite I
  let := Fintype.ofFinite A.X
  simp [xCap,finsum_eq_sum_of_fintype,← Finset.sum_mul,Bits,Nat.card_eq_fintype_card,ZMod.card,Real.log_pow]
  ring

lemma yCap_sum :
    yCap E A R = ∑ᶠ _ : R, ∑ᶠ y, (A.sy y).mass * Real.log (Nat.card Dig) * (E.D / E.Z) := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite A.Y
  simp [yCap,finsum_eq_sum_of_fintype,← Finset.sum_mul,Dig,Nat.card_eq_fintype_card,ZMod.card]
  ring

lemma xPad_open : OpenAir E (xPad E A R I k) (xCap E A R I k) := by
  rw [xCap_sum]
  exact .pi fun _ => .pi fun _ => .pi fun _ => .sector ..

lemma fuel_open : OpenAir E (fuel E A R) (yCap E A R) := by
  rw [yCap_sum]
  exact .pi fun _ => .pi fun _ => .sector ..

end Fresh

variable {E A R I k}

def XTyped (f : E.Ω → X A R I k) := ∀ r i x, Typed (A.sx x) (fun t => f t r i x)
def YTyped (g : E.Ω → Y A R) := ∀ r y, Typed (A.sy y) (fun t => g t r y)
def ZTyped (z : E.Ω → Z A R I k) := ∀ r i p, Typed (A.sz p) (fun t => z t r i p)

variable {f f' : E.Ω → X A R I k} {g : E.Ω → Y A R}

lemma XTyped.add (h : XTyped f) (j : XTyped f') : XTyped (f+f') :=
  fun r i x => (h r i x).add (j r i x)

variable [Finite R] [Finite I]

lemma XTyped.cheap (h : XTyped f) : Cheap f (xCap E A R I k) := by
  rw [xCap_sum]
  exact .pi fun r => .pi fun i => .pi fun x => .typed (h r i x)

lemma YTyped.cheap (h : YTyped g) : Cheap g (yCap E A R) := by
  rw [yCap_sum]
  exact .pi fun r => .pi fun y => .typed (h r y)

lemma xPad_typed (s : E.lex.Seat (xPad E A R I k)) : XTyped s.sym :=
  fun r i x => (xPad_hue E A R I k r i x).seat s

lemma fuel_typed (s : E.lex.Seat (fuel E A R)) : YTyped s.sym :=
  fun r y => (fuel_hue E A R r y).seat s
end Drum
end Apex
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Drum_Form -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

variable {I : Type} [Finite I]
variable {A : Type}

lemma agree_pi {A : I → Type} [∀ i, AddCommGroup (A i)] {f g : E.Ω → ∀ i, A i}
    (h : ∀ i, Agree (fun t => f t i) (fun t => g t i)) :
    Agree f g := fun R d => .pi fun i => h i R d

lemma agreed_at [AddCommGroup A] {f g : E.Ω → A} (h : Agree f g) (d) (τ : E.lex.Trace) :
    τ.May (tap g d) (tap f d) :=
  may fun _ j => (Realm.has_tap d).mpr (h.holds ((Realm.has_tap d).mp j))

section Finsum
variable {x : I → E.Ω → A}

lemma typed_fin [AddCommMonoid A] {k : Sector ι} (h : ∀ i, Typed k (x i)) :
    Typed k (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

lemma color_fin [AddCommMonoid A] (h : ∀ i, Colorful (x i)) :
    Colorful (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

lemma agree_fin [AddCommGroup A] {y : I → E.Ω → A} (h : ∀ i, Agree (x i) (y i)) :
    Agree (∑ᶠ i, x i) (∑ᶠ i, y i) := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

lemma holds_fin [AddCommMonoid A] {R : Realm E} {p : Temp ι} (h : ∀ i, R.Holds (x i) p) :
    R.Holds (∑ᶠ i, x i) p := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact .sum fun i _ => h i

end Finsum

variable {τ : E.lex.Trace} {X : Exact E.Ω}

lemma proj_live {m : ℕ} [NeZero m] {f : E.Ω → ZMod m} (k : Sector ι)
    (h : Colorful f) (l : τ.Live X f) :
    τ.Live X (proj k f) := by
  refine Knows.trans ?_ l
  refine Knows.mk' (fun _ b => Based.exact_iff.mpr (proj_on k h (Based.exact_iff.mp b))) fun d => ?_
  exact may fun _ j => (Realm.has_tap d).mpr (proj_holds k h ((Realm.has_tap d).mp j))

variable {F : Env} {σ : F.Trace} {Y : Exact F.Ω}

lemma live_zero [Zero A] : σ.Live Y (0 : F.Ω → A) :=
  .le (Test.exact_le.mpr fun _ _ _ => rfl)

lemma live_fin [AddCommMonoid A] {x : I → F.Ω → A} (l : ∀ i, σ.Live Y (x i)) :
    σ.Live Y (∑ᶠ i, x i) := by
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_induction _ _ (fun _ _ h j => h.map₂ j (· + ·)) live_zero (fun i _ => l i)
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Drum_Beam -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

abbrev lamp (k : ℕ) (y : E.Ω → Dig) : E.Ω → Bits k := fun t => (y t).val

variable {k : ℕ}

/-- Project the product of cyclic wire and fuel bit to one sector. -/
abbrev beam (j : Sector ι) (x : E.Ω → Bits k) (y : E.Ω → Dig) : E.Ω → Bits k :=
  proj j (x * lamp k y)

namespace beam
variable {x x' : E.Ω → Bits k} {y : E.Ω → Dig} (j : Sector ι)

lemma typed (tx : Colorful x) (ty : Colorful y) :
    Typed j (beam j x y) :=
  proj_typed j (tx.mul (ty.map fun d => (d.val : Bits k)))

lemma live (tx : Colorful x) (ty : Colorful y) {τ : E.lex.Trace} {X : Exact E.Ω}
    (h : τ.Live X x) (g : τ.Live X y) :
    τ.Live X (beam j x y) :=
  proj_live j (tx.mul (ty.map fun d => (d.val : Bits k))) (h.map₂ g (fun a b => a * b.val))

/-- Propagate taps according to all paths of momentum addition. -/
lemma holds {s t : Sector ι} (tx : Typed s x) (ty : Typed t y)
    {R : Realm E} {a b c : ℝ} (h : R.Held x a) (g : R.Held y b)
    (eq : ∀ p ∈ s.cone, ∀ q ∈ t.cone, p+q ∈ j.cone → (p+q) none = 1 →
      c ≤ a * p none + b * q none) :
    R.Held (beam j x y) c :=
  h.product_vert (g.map fun d => (d.val : Bits k)) tx (ty.map fun d => (d.val : Bits k)) eq

lemma zero :
    Agree (beam (k := k) j 0 y) 0 := by
  unfold beam
  rw [zero_mul, agree_zero]
  exact proj_zero j

lemma add (tx : Colorful x) (tx' : Colorful x') (ty : Colorful y) :
    Agree (beam j (x + x') y) (beam j x y + beam j x' y) := by
  unfold beam
  rw [add_mul]
  exact proj_add j (tx.mul (ty.map fun d => (d.val : Bits k))) (tx'.mul (ty.map fun d => (d.val : Bits k)))

lemma neg (tx : Colorful x) (ty : Colorful y) :
    Agree (beam j (-x) y) (-(beam j x y)) := by
  unfold beam
  rw [neg_mul]
  exact proj_neg j (tx.mul (ty.map fun d => (d.val : Bits k)))

lemma mul (tx : Colorful x) (ty : Colorful y) (a : Bits k) :
    Agree (beam j (fun t => a * x t) y) (fun t => a * beam j x y t) := by
  unfold beam
  have h := proj_map j (tx.mul (ty.map fun d => (d.val : Bits k))) (AddMonoidHom.mulLeft a)
  rwa [show (fun t => a * x t) * lamp k y = fun t => a * (x * lamp k y) t from
    funext fun t => mul_assoc ..]

lemma fin {I : Type} [Finite I] {x : I → E.Ω → Bits k}
    (tx : ∀ i, Colorful (x i)) (ty : Colorful y) :
    Agree (beam j (∑ᶠ i, x i) y) (∑ᶠ i, beam j (x i) y) := by
  let := Fintype.ofFinite I
  unfold beam
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact proj_sum j fun i _ => (tx i).mul (ty.map fun d => (d.val : Bits k))
end beam
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Wave_Algebra -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Studio ι}

lemma agree_smul {A : Type} [AddCommGroup A] {x y : E.Ω → A}
    (a : ℤ) (h : Agree x y) : Agree (a • x) (a • y) :=
  h.map (a • AddMonoidHom.id A)

lemma color_smul {A : Type} [AddCommGroup A] {x : E.Ω → A}
    (a : ℤ) (h : Colorful x) : Colorful (a • x) :=
  h.map (a • ·)

lemma typed_lamp {l : Sector ι} {y : E.Ω → Dig} (n : ℕ) (h : Typed l y) :
    Typed l (lamp n y) :=
  h.map (fun d => (d.val : Bits n))

lemma color_lamp {y : E.Ω → Dig} (n : ℕ) (h : Colorful y) :
    Colorful (lamp n y) :=
  h.map (fun d => (d.val : Bits n))

variable {n : ℕ} {x : E.Ω → Bits n} {y : E.Ω → Dig}
    (j : Sector ι)

lemma proj_smul (a : ℤ) (h : Colorful x) :
    Agree (proj j (a • x)) (a • proj j x) :=
  proj_map j h (a • AddMonoidHom.id _)

lemma beam_smul (a : ℤ) (h : Colorful x) (g : Colorful y) :
    Agree (beam j (a • x) y) (a • beam j x y) := by
  rw [beam, smul_mul_assoc]
  exact proj_smul j a (h.mul (color_lamp _ g))

lemma proj_fin {I : Type} [Finite I] {x : I → E.Ω → Bits n} (h : ∀ i, Colorful (x i)) :
    Agree (proj j (∑ᶠ i, x i)) (∑ᶠ i, proj j (x i)) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  exact proj_sum _ fun _ _ => h _

lemma proj_beam {k : Sector ι} (e : j ≤ k) (h : Colorful x) (g : Colorful y) :
    Agree (proj j (beam k x y)) (beam j x y) :=
  proj_nested (h.mul (color_lamp _ g)) e

open Set
variable {k l m : Sector ι} {z : E.Ω → Dig}

abbrev DisjointSlope (m j : Sector ι) :=
  Disjoint (m : Set (Slope ι)) (j : Set (Slope ι))

lemma mirror_trip (via : Sector ι) (tx : Typed k x) (ty : Typed l y) (tz : Typed m z)
    (dis : DisjointSlope m j)
    (cover : ∀ p ∈ k.cone, ∀ q ∈ l.cone, ∀ r ∈ m.cone,
      p+q+r ∈ j.cone → (p+q+r) none = 1 → p+q ∈ via.cone) :
    Agree (beam j (beam via x y) z) (beam j (x * lamp n y) z) := by
  have a : Apart {()} (fun _ => via) := by simp [Apart]
  have h := triple_cover tx (typed_lamp _ ty) (typed_lamp _ tz) dis a
    (fun p hp q hq r hr ht e => ⟨(),by simp,cover p (interior_subset hp) q (interior_subset hq)
      r (interior_subset hr) (interior_subset ht) e⟩)
  rw [Finset.sum_singleton] at h
  exact h.symm

/-- Route through intermediate projection sectors. Under
disjointness, voting and coverage hypotheses we can effectively bypass
the intermediate projections. -/
lemma routed_trip {I : Type} [Finite I] (via : I → Sector ι)
    (tx : Typed k x) (ty : Typed l y) (tz : Typed m z)
    (dis : DisjointSlope m j)
    (c : ℤ) (w : I → ℤ) (value : ∀ i, w i ≠ 0 → w i = c)
    (apart : ∀ i u, i ≠ u → w i ≠ 0 → w u ≠ 0 →
      Disjoint (interior (via i : Set (Slope ι))) (interior (via u : Set (Slope ι))))
    (cover : c ≠ 0 → ∀ p ∈ k.cone, ∀ q ∈ l.cone, ∀ r ∈ m.cone,
      p+q+r ∈ j.cone → (p+q+r) none = 1 → ∃ i, w i ≠ 0 ∧ p+q ∈ (via i).cone) :
    Agree (∑ᶠ i, w i • beam j (beam (via i) x y) z) (c • beam j (x * lamp n y) z) := by
  let := Fintype.ofFinite I
  let s := Finset.univ.filter (w · ≠ 0)
  have a : Apart s via := fun i hi u hu ne =>
    apart i u ne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hu).2
  have eq : (∑ᶠ i, w i • beam j (beam (via i) x y) z) =
      c • ∑ i ∈ s, beam j (beam (via i) x y) z := by
    rw [finsum_eq_sum_of_fintype,Finset.smul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    next h => rw [value i h]
    next h => simp [not_ne_iff.mp h]
  rw [eq]
  by_cases ne : c = 0
  · rw [ne,zero_smul,zero_smul]
    exact Agree.refl 0
  refine agree_smul c (triple_cover tx (typed_lamp _ ty) (typed_lamp _ tz) dis a ?_).symm
  intro p hp q hq r hr ht h
  obtain ⟨i,n,v⟩ := cover ne p (interior_subset hp) q (interior_subset hq)
    r (interior_subset hr) (interior_subset ht) h
  exact ⟨i,by simp [s,n],v⟩

section
variable {I : Type} [Finite I] {A : Type} [AddCommGroup A]

lemma fin_sub (f g : I → A) : (∑ᶠ i, (f i - g i)) = (∑ᶠ i, f i) - ∑ᶠ i, g i := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.sum_sub_distrib]

lemma fin_add (f g : I → A) : (∑ᶠ i, (f i + g i)) = (∑ᶠ i, f i) + ∑ᶠ i, g i := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]

lemma smul_fin (c : ℤ) (f : I → A) : c • ∑ᶠ i, f i = ∑ᶠ i, c • f i := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.smul_sum]

lemma fin_smul (c : I → ℤ) (x : A) : (∑ᶠ i, c i) • x = ∑ᶠ i, c i • x := by
  let := Fintype.ofFinite I
  simp only [finsum_eq_sum_of_fintype,Finset.sum_smul]
end
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Drum_Path -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {A : Problem ι} {R I : Type} {k : ℕ}
variable {f f' : E.Ω → X A R I k} {g : E.Ω → Y A R}

abbrev Paths (A : Problem ι) (z : A.Z) := {p : A.X × A.Y // A.edge p.1 p.2 z}

lemma slot_paths (A : Problem ι) (f : A.X → E.Ω → Bits k) (g : A.Y → E.Ω → Dig) (z) :
    A.slot f g z = ∑ᶠ p : Paths A z, beam (A.sz z) (f p.1.1) (g p.1.2) := by
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  unfold Problem.slot
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun p : A.X × A.Y => A.edge p.1 p.2 z) _ (by simp) (fun p => beam (A.sz z) (f p.1) (g p.2))

lemma output_paths (r i z) :
    (fun t => output A f g t r i z) =
      ∑ᶠ p : Paths A z, beam (A.sz z) (fun t => f t r i p.1.1) (fun t => g t r p.1.2) :=
  slot_paths A (fun x t => f t r i x) (fun y t => g t r y) z

lemma output_typed (tx : XTyped f) (ty : YTyped g) :
    ZTyped (output A f g) := by
  intro r i z
  rw [output_paths]
  exact typed_fin fun _ => beam.typed _ (tx ..).color (ty ..).color

variable [Finite R] [Finite I]

lemma output_add (tx : XTyped f) (tx' : XTyped f') (ty : YTyped g) :
    Agree (output A (f+f') g) (output A f g + output A f' g) := by
  refine agree_pi fun r => agree_pi fun i => agree_pi fun z => ?_
  change Agree _ ((fun t => output A f g t r i z) + fun t => output A f' g t r i z)
  rw [output_paths,output_paths,output_paths,← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  exact agree_fin fun _ => beam.add _ (tx ..).color (tx' ..).color (ty ..).color

lemma output_live (tx : XTyped f) (ty : YTyped g)
    {τ : E.lex.Trace} {G : Exact E.Ω} (h : τ.Live G f) (j : τ.Live G g) :
    τ.Live G (output A f g) := by
  refine Live.pi fun r => Live.pi fun i => Live.pi fun z => ?_
  rw [output_paths]
  exact live_fin fun p => beam.live _ (tx ..).color (ty ..).color
    (h.map fun f => f r i p.1.1) (j.map fun g => g r p.1.2)

lemma output_held (tx : XTyped f) (ty : YTyped g)
    {a b} (ran : A.Range a b)
    {d e c : ℝ} (eq : ∀ q ∈ Set.Icc a b, c ≤ d*(1-q) + e*q)
    {S : Realm E} (h : S.Held f d) (j : S.Held g e) :
    S.Held (output A f g) c := by
  refine .pi fun r => .pi fun i => .pi fun z => ?_
  rw [output_paths]
  refine holds_fin fun p => beam.holds _ (tx ..) (ty ..)
    (h.map fun f => f r i p.1.1) (j.map fun g => g r p.1.2) ?_
  intro x hx y hy m e
  have k := eq _ (ran _ _ _ p.2 x hx y hy m e)
  change x none + y none = 1 at e
  rwa [← e, add_sub_cancel_right] at k

/-- Propagate taps by the range of fuel shares. -/
lemma output_may (tx : XTyped f) (ty : YTyped g)
    {a b} (ran : A.Range a b)
    {d e c : ℝ} (eq : ∀ q ∈ Set.Icc a b, c ≤ d*(1-q) + e*q)
    (τ : E.lex.Trace) :
    τ.May (tap (output A f g) c) (tap f d + tap g e) := by
  apply may
  simp only [tap, Realm.has_add, Realm.has_tap]
  exact fun _ h => output_held tx ty ran eq h.1 h.2

lemma output_may_fee (tx : XTyped f) (ty : YTyped g)
    {a b} (ran : A.Range a b)
    {d e c δ : ℝ} (nn : 0 ≤ δ) (eq : ∀ q ∈ Set.Icc a b, c ≤ (d+δ)*(1-q) + e*q)
    (τ : E.lex.Trace) :
    τ.May (tap (output A f g) c) (tap f d + tap g e) (δ * xCap E A R I k) := by
  have s := (tx.cheap.climb τ (le_add_of_nonneg_right nn) (a := d)).up
    (Test.fst_le (T := tap g e))
  simpa using (output_may tx ty ran eq τ).trans (s.add (.le Test.snd_le))
end Drum
end Apex
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Drum_Return -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {A : Problem ι} {R I : Type} {k : ℕ}
variable {f f' : E.Ω → X A R I k} {g : E.Ω → Y A R}

variable [Finite R] [Finite I]
  (spirit : Spirit E) {a b M claim : ℝ}
  (ready : Ready A k a b M claim) (small : (Nat.card I : ℝ) * k ≤ M)
  (w : E.lex.Seat (fuel E A R))

include spirit ready small

lemma forwardH (tx : XTyped f)
    {τ : E.lex.Trace} {G : Exact E.Ω}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    val E R I k a b claim ≤
      (τ.enlarge {w.root}).H (G + tap w.sym) (output A f w.sym) +
        (2*k + 1/a) * (xCap E A R I k - τ.H G f) := by
  have j := spirit.lower ready small (w.add_good h n 0) (l.enlarge_left _ _)
    (.le Test.snd_le) tx (fuel_typed w)
  rwa [H_fresh w h n l, (fuel_open ..).rate, add_sub_add_right_eq_sub] at j

omit spirit ready small in
/-- Three scalar propagation checks. -/
structure Safe (a b : ℝ) (m u δ : ℝ) : Prop where
  nn : 0 ≤ δ
  fwd : ∀ q ∈ Set.Icc a b, 1+u ≤ (1+δ)*(1-q) + m*q
  down : ∀ q ∈ Set.Icc a b, -(1+u) ≤ (-1+δ)*(1-q) + (-m)*q
  up : ∀ q ∈ Set.Icc a b, 1 ≤ (1+δ)*(1-q) + 0*q

/-- Activation on an auxiliary pad supports a return-price bound;
use the LEX Trampoline. -/
lemma return_trip (tx : XTyped f) {m u δ} (safe : Safe a b m u δ) :
    Bounce w f (output A f w.sym) m u
      ((xCap E A R I k - val E R I k a b claim) + 3*(δ*xCap E A R I k)) := by
  have tw := fuel_typed w
  apply Trampoline.bounce (p := xPad E A R I k)
    (yp := fun z => output A z.sym w.sym) (cap := xCap E A R I k)
  exact {
    xknown _ := output_live tx tw (.le Test.fst_le) (.le Test.snd_le)
    pknown z _ := output_live (xPad_typed z) tw (.le Test.fst_le) (.le Test.snd_le)
    copy z _ := (tx.add (xPad_typed z)).cheap.unit _
    forward z τ := by
      simpa using (agreed_at (output_add tx (xPad_typed z) tw) _ τ).trans
        (output_may_fee (tx.add (xPad_typed z)) tw ready.range safe.nn safe.fwd τ)
    up z := output_may_fee (xPad_typed z) tw ready.range safe.nn safe.up
    down z := output_may_fee (xPad_typed z) tw ready.range safe.nn safe.down
    active z hz := by
      have h := forwardH spirit ready small w (xPad_typed z) (z.good 0) .refl (by simpa)
      rw [H_self, (xPad_open ..).rate,sub_self,mul_zero,add_zero, start_enlarge,
        Finset.union_comm, Finset.singleton_union] at h
      rw [add_comm]
      exact (sub_add_cancel _ _).ge.trans (add_le_add le_rfl h)
  }

omit spirit ready small in
lemma safe_zero (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    Safe a b 0 0 (2*b) := by
  have t : ∀ q ∈ Set.Icc a b, b ≤ 2*b*(1-q) := by
    intro q h
    nlinarith only [ha,hab,h.2.trans hb]
  constructor
  · linarith only [ha,hab]
  all_goals
    intro q h
    linarith only [ha,h.1,h.2,t q h]

/-- Activation return: entropy injection with fresh fuel. -/
lemma liftH (tx : XTyped f)
    {τ : E.lex.Trace} {G : Exact E.Ω}
    (h : τ.Good G) (l : τ.Live G f) (n : w.root ∉ τ.roots) :
    τ.H G f ≤
      (τ.enlarge {w.root}).H (G + tap w.sym) (output A f w.sym) +
        ((xCap E A R I k - val E R I k a b claim) + 3*(2*b*xCap E A R I k)) :=
  H_bounce (return_trip spirit ready small w tx (safe_zero ready.a_pos.le ready.a_le ready.b_le))
    n h l (output_live tx (fuel_typed w) (l.enlarge_left _ _) (.le Test.snd_le))
end Drum
end Apex
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Leak_Cross -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

namespace Ping
variable {f g : A.Wire → E.Ω → Dig} {d ρ a : ℝ}

lemma paths (z : A.Z) :
    sum f z = ∑ᶠ p : Paths A z, proj (A.sz z) (f (.inl p.1.1) * f (.inr p.1.2)) := by
  let := Fintype.ofFinite A.X
  let := Fintype.ofFinite A.Y
  simp_rw [sum,finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact Finset.sum_subtype (p := fun p : A.X × A.Y => A.edge p.1 p.2 z) _ (by simp)
    (fun p => proj (A.sz z) (f (.inl p.1) * f (.inr p.2)))

lemma Typed.live (hf : Typed f) (live : τ.Live G (wire f)) :
    τ.Live G (gate f) := by
  refine Live.pi fun z => ?_
  change τ.Live G (sum f z)
  rw [paths]
  exact live_fin fun p => proj_live _ ((hf _).color.mul (hf _).color)
    (live.map (fun s => s _ * s _))

lemma Typed.sub (hf : Typed f) (hg : Typed g) :
    Typed (f-g) := fun i => (hf i).sub (hg i)

def fee (E : Studio ι) (i : A.Wire) :=
  (A.color i).mass * Real.log 2 * (E.D / E.Z)

lemma Typed.cheap (hf : Typed f) (i) : Cheap (f i) (fee E i) := by
  simpa [fee,Nat.card_eq_fintype_card, Dig,ZMod.card] using Cheap.typed (hf i)

lemma Typed.pack (hf : Typed f) : Cheap (wire f) (cap E A) :=
  Cheap.pi hf.cheap

/-- Recover gate g-bits with bump by tapping difference inputs higher.
Products subtract to cross terms; each uses a difference bit with share at least `a`. -/
lemma recover (hf : Typed f) (hg : Typed g) (pos : 0 < a)
    (r : A.Range a (1-a)) (le : ρ ≤ 1) :
    τ.May (tap (gate g) (d+ρ))
      (tap (wire f) d + tap (wire g) d +
        tap (gate f) (d+ρ) + tap (wire f - wire g) (d+1/a)) := by
  apply may
  simp only [tap, Realm.has_add, Realm.has_tap]
  rintro S ⟨⟨⟨l,m⟩,o⟩,n⟩
  change S.Held (wire (f-g)) _ at n
  suffices e : S.Held (gate f - gate g) (d+ρ) by
    simpa using o.sub e
  refine .pi fun z => ?_
  change S.Held (sum f z - sum g z) _
  let := Fintype.ofFinite (Paths A z)
  rw [paths,paths,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_sub_distrib]
  refine .sum fun t _ => ?_
  apply (proj_sub _ ((hf _).color.mul (hf _).color)
    ((hg _).color.mul (hg _).color)).holds
  let x : A.Wire := .inl t.1.1
  let y : A.Wire := .inr t.1.2
  rw [show f x * f y - g x * g y = f x * (f-g) y + (f-g) x * g y by
    rw [Pi.sub_apply,Pi.sub_apply]; ring]
  have h := hf.sub hg
  apply (proj_add _ ((hf _).color.mul (h _).color)
    ((h _).color.mul (hg _).color)).symm.holds
  refine ((l.map (· x)).product_vert (n.map (· y)) (hf x) (h y) ?_).add
    ((n.map (· x)).product_vert (m.map (· y)) (h x) (hg y) ?_)
  all_goals
    intro p hp q hq hz e
    obtain ⟨lo,hi⟩ := r _ _ _ t.2 p hp q hq hz e
    change p none + q none = 1 at e
    apply le_trans (add_le_add le_rfl le)
    field_simp
    linarith only [lo,hi,e, congrArg (fun t => d * a * t) e]

end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Leak_Break -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

structure Pack (E : Studio ι) (A : Problem ι) (R I : Type) (k : ℕ) where
  f : E.Ω → X A R I k
  g : E.Ω → Y A R
  tx : XTyped f
  ty : YTyped g

namespace Pack
variable (P : Pack E A R I k)

/-- Digit expansion to binary, sharing Y. -/
def bit : ((A.repeatOn R (I × Fin k))).Wire → E.Ω → Dig :=
  Sum.elim (fun x t => read (P.f t x.1 x.2.1.1 x.2.2) x.2.1.2)
    (fun y t => P.g t y.1 y.2)

lemma typed : Ping.Typed P.bit := by
  rintro (x | y)
  · exact (P.tx ..).map (fun b => read b x.2.1.2)
  · exact P.ty ..

def all (t) := (P.f t,P.g t)

lemma live (l : τ.Live G P.all) : τ.Live G (Ping.wire P.bit) := by
  refine Live.pi ?_
  rintro (x | y)
  · exact l.map fun p => read (p.1 x.1 x.2.1.1 x.2.2) x.2.1.2
  · exact l.map fun p => p.2 y.1 y.2

lemma height (l : τ.Live G P.all) (g : τ.Good G) :
    τ.H G P.all ≤ τ.H G (Ping.wire P.bit) := by
  refine g.H_mono (P.live l) fun _ _ h => Prod.ext ?_ ?_
  · exact funext fun r => funext fun i => funext fun x =>
      ext fun j => congrFun h (.inl (r,(i,j),x))
  · exact funext fun r => funext fun y => congrFun h (.inr (r,y))

def tick (z : ((A.repeatOn R (I × Fin k))).Z) := z.2.1.2

def atX (s : Bits k → Bits k) : E.Ω → X A R I k :=
  fun t r i x => s (P.f t r i x)

omit [Finite R] [Finite I] in
lemma type_at (s) : XTyped (P.atX s) := fun r i x => (P.tx r i x).map _

/-- Single cyclic output when X inputs transformed. -/
def view (s : Bits k → Bits k) (z : ((A.repeatOn R (I × Fin k))).Z) :=
  fun t => output A (P.atX s) P.g t z.1 z.2.1.1 z.2.2

def raise (j : Fin k) (x : Bits k) := scale j * x

def loft (j : Fin k) (x : Bits k) := lift j (read x j)

/-- Output after shift of X inputs, bringing digit j to the high bit. -/
def raised (z) := P.view (raise (tick z)) z

private lemma map_sum {J M N : Type} [Finite J] [AddCommMonoid M] [AddCommMonoid N]
    (e : M →+ N) (v : J → E.Ω → M) :
    (fun t => e ((∑ᶠ i, v i) t)) = ∑ᶠ i, fun t => e (v i t) := by
  let := Fintype.ofFinite J
  funext
  simp [finsum_eq_sum_of_fintype]

lemma raised_agree (z) :
    Agree (P.raised z) (fun t => scale (tick z) * P.view id z t) := by
  have via := map_sum (E := E) (AddMonoidHom.mulLeft (scale (tick z)))
    (J := Paths A z.2.2)

  rw [show (fun t => scale (tick z) * P.view id z t) =
    (fun t => AddMonoidHom.mulLeft (scale (tick z))
      ((fun u => output A P.f P.g u z.1 z.2.1.1 z.2.2) t)) from rfl]
  rw [output_paths,via,raised]
  unfold view
  rw [output_paths]
  exact agree_fin fun p => beam.mul _ (P.tx ..).color (P.ty ..).color _

/-- Split into lower-digit term and an isolated digit j term. -/
lemma raised_peel (z) :
    Agree (P.raised z) (P.view (low (tick z)) z + P.view (loft (tick z)) z) := by
  unfold raised view
  rw [show P.atX (raise (tick z)) = P.atX (low (tick z)) + P.atX (loft (tick z)) from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => peel ..]
  intro S p
  exact (output_add (P.type_at _) (P.type_at _) P.ty S p).map
    (fun v => v z.1 z.2.1.1 z.2.2)

def paths (z : ((A.repeatOn R (I × Fin k))).Z) : Paths A z.2.2 ≃ Paths (A.repeatOn R (I × Fin k)) z where
  toFun p := ⟨((z.1,z.2.1,p.1.1),(z.1,p.1.2)),rfl,rfl,rfl,p.2⟩
  invFun p := ⟨(p.1.1.2.2,p.1.2.2),p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext
    (Prod.ext p.2.1.symm (Prod.ext p.2.2.2.1.symm rfl)) (Prod.ext p.2.2.1.symm rfl)

/-- Isolated term agrees with embedding of the binary output. -/
lemma loft_agree (z : ((A.repeatOn R (I × Fin k))).Z) :
    Agree (P.view (loft (tick z)) z) (fun t => lift (tick z) (Ping.sum P.bit z t)) := by
  rw [Ping.paths z, ← finsum_comp_equiv (paths z),map_sum]
  unfold view
  rw [output_paths]
  refine agree_fin fun p => ?_
  refine Agree.trans (Agree.of_eq ?_)
    (proj_map _ ((P.typed _).color.mul (P.typed _).color) _)
  unfold beam
  apply congrArg (ANG.proj (A.sz z.2.2))
  funext
  exact (link ..).symm

end Pack
end Roll
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Leak_Exchange -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

namespace Ping
variable {f g : A.Wire → E.Ω → Dig} {d ρ a : ℝ}

/-- Input bits `d`, gate bits bumped above by `ρ` (with foot at zero). -/
def strike (G : Exact E.Ω) (f : A.Wire → E.Ω → Dig) (d ρ : ℝ) :=
  G.stamp 0 + tap (wire f) d + tap (gate f) (d+ρ)

/-- Walk from `strike` to costly taps with a fresh system, giving
a lower bound on any such bid (`cost` includes any fees paid for inputs).

In the enlargement:

* `prep`, `half`: also buy fresh inputs at `d`, then climb with difference bits.
  Recover fresh gate with bump.
* `hang`: offset `D` on fresh inputs/gate, zero on differences.
* `hunt`: stitch with it, then recover original inputs; read off the price. -/
lemma exchange {cost : ℝ} (hf : Typed f) (live : τ.Live G (wire f)) (good : τ.Good G)
    (bid : τ.Bid none (strike G f d ρ) cost)
    (pos : 0 < a) (r : A.Range a (1-a)) (low : 0 ≤ ρ) (le : ρ ≤ 1) (nn : 0 ≤ d)
    (P : Crowd E A) (apart : Disjoint τ.roots P.roots) :
    ρ * activation P ≤ cost + (1/a) * cap E A - (d+1/a) * τ.H G (wire f) := by
  have meal (t) : τ.Good (G.stamp 0 + tap (wire f) t) :=
    (good.stamp 0).tap (Knows.stamp_r.mpr live) _
  have hot : τ.Good (strike G f d ρ) :=
    (meal d).tap ((Knows.stamp_r.mpr (hf.live live)).up Test.fst_le) _
  let σ := τ.enlarge P.roots
  have prep : σ.Bid none (strike G f d ρ + tap P.sym d) (cost + d * cap E A) :=
    (hot.enlarge (P.good d) apart).bid.mono (by
      rw [hot.enlarge_p (P.good d) apart,base]
      exact add_le_add (bid.cold hot) le_rfl)
  let D := 1/a
  have dn : 0 ≤ D := by unfold D; positivity
  have pay : σ.May (tap (wire f - P.sym) (d+D)) (tap (wire f - P.sym) d)
      (((d+D)-d) * cap E A) :=
    (hf.sub (typed P)).pack.climb σ (le_add_of_nonneg_right dn)
  unfold strike at prep
  have half := (prep.use pay (Test.tap_sub (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))).free
    (recover hf (typed P) pos r le (d := d)) (by
      rw [show wire (crew P) = P.sym from rfl]
      (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
  have late : σ.Bid none (G.stamp 0 + tap (wire f) + tap P.sym D) (D * cap E A) :=
    ((meal 0).enlarge (P.good D) apart).bid.mono (by
      rw [(meal 0).enlarge_p (P.good D) apart,base,good.H_at live le_rfl,zero_mul,zero_add])
  have bell := late.free ((gate_live P σ D).at_depth D) Test.snd_le
  have hang := bell.free
    (May.le (A := tap (wire f - P.sym)) (B := tap (wire f) + tap P.sym D)
      (Test.tap_sub Test.fst_le ((Test.exact_mono dn).trans Test.snd_le))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))

  have hunt : σ.Bid none (G.stamp 0 + (tap (wire f - P.sym) (d+D) + high P (d+D) ρ)) _ :=
    half.stitch hang (.add
      (.retain_plain (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by rw [Test.stamp_stamp]; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
      (by unfold high; (repeat' first | apply Test.Stitch.add | apply Test.Stitch.tap | apply Test.Stitch.retain_plain | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft]) <;> linarith only))
  have result := (hunt.down ?_).cold
    ((meal (d+D)).enlarge (high_good P (d+D) ρ) apart)
  · rw [(meal (d+D)).enlarge_p (high_good P (d+D) ρ) apart,
      good.H_at live (add_nonneg nn dn)] at result
    change _ ≤ cost + D * _ - (d+D)*_
    linarith only [result,high_bound P (d+D) ρ low]
  · exact Test.both (Test.both Test.fst_le
      (Test.tap_of_sub P.sym (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by unfold high; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))

end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Leak_Tray -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

namespace Ping
variable {f g : A.Wire → E.Ω → Dig} {d ρ a : ℝ}

variable {α β : Type}
variable {p p₁ p₂ : A.Wire → ℝ} {q q₁ q₂ : A.Z → ℝ}
variable {V : A.Z → E.Ω → α}
variable {x y : ℝ}

def cost (E : Studio ι) (p : A.Wire → ℝ) :=
  ∑ᶠ i, p i * fee E i

/-- Buy all of: foot at zero, taps at `p` on input bits, `q` on per-output signals.
`x` tracks budget in excess of capacity toll to read these input bits. -/
def Tray (τ : E.lex.Trace) (G : Exact E.Ω) (f : A.Wire → E.Ω → Dig)
    (V : A.Z → E.Ω → α) (p : A.Wire → ℝ) (q : A.Z → ℝ) (x : ℝ) :=
  τ.Bid none (G.stamp 0 + (∑ᶠ i, tap (f i) (p i)) + ∑ᶠ z, tap (V z) (q z)) (x + cost E p)

private lemma pass {B C : Exact E.Ω} (h : τ.Bid none B x)
    (e : ∀ S : Realm E, S.Has B → S.Has C) :
    τ.Bid none C x :=
  (h.free (may e) le_rfl).down Test.snd_le

namespace Tray

/-- Baseline by paying for input taps. -/
lemma serve (hf : Typed f) (live : τ.Live G (wire f)) (good : τ.Good G)
    (pos : ∀ i, 0 ≤ p i) (out : ∀ S : Realm E,
      (∀ i, S.Held (f i) (p i)) → ∀ z, S.Held (V z) (q z)) :
    Tray τ G f V p q 0 := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,cost,finsum_eq_sum_of_fintype]
  have fill := (good.stamp 0).bid
  rw [good.zero] at fill
  have charge i : τ.May (tap (f i) (p i)) (G.stamp 0) (p i * fee E i) := by
    simpa using ((hf.cheap i).climb τ (pos i)).trans ((live.map (· i)).at_depth 0)
  apply pass (fill.use (May.sum fun i _ => charge i) le_rfl)
  simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun S h => ⟨h,out S h.2⟩

/-- Initialize by reading a live signal (input depths zero). -/
lemma toast (live : τ.Live G (wire f)) (good : τ.Good G)
    {F : E.Ω → β} (meal : τ.Live G F)
    (out : ∀ S : Realm E, S.Held F 1 → ∀ z, S.Held (V z) (q z)) :
    Tray τ G f V (fun _ => 0) q (τ.H G F) := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,cost,finsum_eq_sum_of_fintype,zero_mul,Finset.sum_const_zero,add_zero]
  apply pass ((good.H_bid meal).free (live.at_depth 0) Test.fst_le)
  simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun S h => ⟨⟨h.1.1,fun i => h.2.map (· i)⟩,out S h.1.2⟩

lemma replace {W : A.Z → E.Ω → β} (h : Tray τ G f V p q x)
    (out : ∀ S : Realm E, (∀ i, S.Held (f i) (p i)) →
      ∀ z, S.Held (V z) (q z) → S.Held (W z) (q z)) :
    Tray τ G f W p q x := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,finsum_eq_sum_of_fintype] at *
  apply pass h
  simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun S s => ⟨s.1,fun z => out S s.1.2 z (s.2 z)⟩

/-- Stitch offsets into taps. -/
lemma carry (h : Tray τ G f V p₁ q₁ x) (k : Tray τ G f V p₂ q₂ 0)
    (e : ∀ i, p i = p₁ i + p₂ i) (l : ∀ z, q z ≤ q₁ z + q₂ z) :
    Tray τ G f V p q x := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,finsum_eq_sum_of_fintype] at *
  rw [show cost E p = cost E p₁ + (0 + cost E p₂) by
    simp [cost,finsum_eq_sum_of_fintype,e,add_mul,Finset.sum_add_distrib], ← add_assoc]
  refine h.stitch k (.add (.add (.retain_plain (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by rw [Test.stamp_stamp]; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
    (.sum fun i _ => .tap _ _ ?_ ?_ (e i).le)) (.sum fun z _ => .tap _ _ ?_ ?_ (l z)))
  · exact (Test.le_total (fun i => tap (f i) (p₁ i)) i).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
  · exact (Test.le_total (fun i => tap (f i) (p₂ i)) i).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
  · exact (Test.le_total (fun z => tap (V z) (q₁ z)) z).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
  · exact (Test.le_total (fun z => tap (V z) (q₂ z)) z).trans (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))

lemma settle (h : Tray τ G f (sum f) (fun _ => d) (fun _ => d+ρ) x) :
    τ.Bid none (strike G f d ρ) (x + d * cap E A) := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  unfold Tray at h
  simp only [finsum_eq_sum_of_fintype] at h
  rw [show d * cap E A = cost E (A := A) (fun _ => d) by rw [cap,cost,mul_finsum]; rfl]
  apply pass h
  simp only [strike,tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun _ s => ⟨⟨s.1.1,.pi s.1.2⟩,.pi s.2⟩

end Tray
end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Leak_Stagger -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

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

/-- Stagger depth for bit index `j` (two extra per index lower). -/
def time (j : Fin k) : ℝ := 2*k - 2*j.val

lemma time_lower (j : Fin k) : 0 ≤ time j := sub_nonneg.mpr (by gcongr; exact j.isLt.le)
lemma time_upper (j : Fin k) : time j ≤ 2*k := sub_le_self _ (by positivity)

def before : ((A.repeatOn R (I × Fin k))).Wire → ℝ :=
  Sum.elim (fun x => time x.2.1.2) (fun _ => 0)

section
variable {S : Realm E} (h : ∀ i, S.Held (P.bit i) (before i))
include h

private lemma y : S.Held P.g 0 :=
  .pi fun r => .pi fun y => h (.inr (r,y))

private lemma low_input (j : Fin k) : S.Held (P.atX (low j)) (time j + 2) := by
  refine .pi fun r => .pi fun s => .pi fun x => ?_
  unfold atX low
  rw [← Finset.sum_fn]
  refine .sum fun i _ => ?_
  by_cases l : i < j
  · simp only [ite_eq_left l]
    apply ((h (.inl (r,(s,i),x))).map
      (fun b => (b.val : Bits k) * 2 ^ i.val * scale j)).down
    change time j + 2 ≤ time i
    have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ _ from l)
    unfold time
    linarith
  · simp only [ite_eq_right l]
    exact .constant _

private lemma raise_input (j : Fin k) : S.Held (P.atX (raise j)) (time j) := by
  rw [show P.atX (raise j) = P.atX (low j) + P.atX (loft j) from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => peel ..]
  refine ((P.low_input h j).down (by linarith)).add
    (.pi fun r => .pi fun s => .pi fun x => ?_)
  exact (h (.inl (r,(s,j),x))).map (lift j)

end

private lemma onward {S : Realm E} (r : A.Range a b)
    {s z} {c d e : ℝ} (x : S.Held (P.atX s) d) (y : S.Held P.g e)
    (le : ∀ q ∈ Set.Icc a b, c ≤ d*(1-q) + e*q) :
    S.Held (P.view s z) c :=
  (output_held (P.type_at _) P.ty r le x y).map (fun v => v z.1 z.2.1.1 z.2.2)

/-- Movement from staggering X bits, for output on shifted inputs
(`b` = upper share endpoint for lower bound). -/
def front (b : ℝ) (z : ((A.repeatOn R (I × Fin k))).Z) := (1-b)*time (tick z)
def peak (z) := P.view (loft (tick z)) z

variable (ready : Ready A k a b M claim) (live : τ.Live G P.all) (good : τ.Good G)
include ready live good

/-- Read isolated digit terms. Stitch output taps with stagger offsets
to read shifted outputs, also read the parts from lower bits alone
(deeper enough to cover the one-unit bump), so read the isolated terms. -/
lemma crest : Tray τ G P.bit P.peak before (fun z => 1 + front b z)
    (τ.H G (output A P.f P.g)) := by
  have meal : Tray τ G P.bit P.raised (fun _ => 0) (fun _ => 1)
      (τ.H G (output A P.f P.g)) := by
    refine Tray.toast (P.live live) good
      (output_live P.tx P.ty (live.map Prod.fst) (live.map Prod.snd))
      fun S h z => (P.raised_agree z).symm.holds ?_
    exact h.map (fun v => scale (tick z) * v z.1 z.2.1.1 z.2.2)
  have offset : Tray τ G P.bit P.raised before (front b) 0 := by
    refine Tray.serve P.typed (P.live live) good
      (Sum.rec (fun _ => time_lower _) (fun _ => le_rfl))
      fun S h z => P.onward ready.range (P.raise_input h _) (P.y h) ?_
    intro q k
    unfold front
    nlinarith only [k.2,time_lower (tick z)]
  refine (meal.carry offset (fun _ => (zero_add _).symm) (fun _ => le_rfl)).replace ?_
  intro S h z o
  have low : S.Held (P.view (low (tick z)) z) (1 + front b z) := by
    apply P.onward ready.range (P.low_input h _) (P.y h)
    intro q k
    unfold front
    nlinarith only [ready.b_le,k.2,time_lower (tick z)]
  simpa [peak] using ((P.raised_peel z).holds o).sub low

/-- Read binary outputs with bump above uniform depth on input bits.
Stitch to move out of stagger depths (uses lower share endpoint for lower bound). -/
lemma release :
    Tray τ G P.bit (Ping.sum P.bit) (fun _ => 2*k)
      (fun _ => 2*k + (1-(b-a)*(2*k))) (τ.H G (output A P.f P.g)) := by
  have offset : Tray τ G P.bit P.peak (fun i => 2*k - before i)
      (fun z => 2*k - front a z) 0 := by
    refine Tray.serve P.typed (P.live live) good ?_ ?_
    · rintro (x|y)
      · exact sub_nonneg.mpr (time_upper _)
      · exact sub_nonneg.mpr (show 0 ≤ _ by positivity)
    intro S h z
    refine P.onward ready.range (d := 2*k - time (tick z)) (e := 2*k - 0) ?_ ?_ ?_
    · exact .pi fun r => .pi fun i => .pi fun x =>
        (h (.inl (r,(i,tick z),x))).map (lift (tick z))
    · exact .pi fun r => .pi fun y => h (.inr (r,y))
    · intro q l
      unfold front
      nlinarith only [l.1,time_lower (tick z)]
  refine ((P.crest ready live good).carry offset (fun _ => by ring) ?_).replace ?_
  · intro z
    unfold front
    nlinarith only [time_upper (tick z),ready.a_le]
  · intro S _ z h
    exact ((P.loft_agree z).holds h).by_eq (fun _ _ e => inj (tick z) e)

end Pack
end Roll
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Paint_Fuel -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open Wind Apex Gate

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}

lemma carry_pi {L : Kit C} (tr : L.Traffic) {I : Type} [Fintype I]
    {A : I → Type} (x : ∀ i, Station C (A i)) (i) :
    (L.box (x i)).Carries id (L.box (piSt x)) (· i) :=
  tr.inlet (x i).ready (piSt x).ready (Reel.inlet_pi i)

variable {ι : Type} [Fintype ι] {E : Studio ι}

lemma carry_air {I : Type} [Finite I] {A : I → Type} (tr : E.kit.Traffic)
    (x : ∀ i, Station E.C (A i)) (i) :
    (E.kit.box (x i)).Carries id (E.kit.box (piAir (F := E) x)) (· i) :=
  letI := Fintype.ofFinite I; carry_pi tr x i

lemma fuel_flake [WAPI] (est : Estate E.kit) {A : Problem ι} {R : Type} [Finite R]
    (z : E.lex.Seat (Drum.fuel E A R)) (r y) :
    Flake (A.sy y) (fun u => ((z.sym u r y).val : ℤ)) := by
  let x y := sectorStation E.C E.a (A.sy y) Dig
  let station (_ : R) := piAir (F := E) x
  have j := (carry_air est.traffic x y).trans ((carry_air est.traffic station r).comp (· y))
  let g (b : Dig) : ℤ := b.val
  refine Flake.seat est.traffic z (y := fun f => g (f r y))
    ((Drum.fuel_hue E A R r y).by_eq (fun _ _ => congrArg g))
    ((crisp_fresh est E.a (A.sy y) g).1.carry (j.comp g)) ?_
  intro f
  unfold g
  rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ (f r y).val_lt

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Machine -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical

/-- A translator machine on this shape grid in this LEX price system. -/
structure Machine (E : Env) (g : Grid) where
  Typed (α : Shape g) (x : E.Ω → α.Label) : Prop
  dummy (α : Shape g) : Station E.C α.Label
  F : Type
  fuel : Station E.C F
  delay : ℝ
  T (f : E.Seat fuel) (α : Shape g) (x : E.Ω → α.Label) : E.Ω → α.Label

namespace Machine

variable {E : Env} {g : Grid} (M : Machine E g)

/-- Compatibility conditions not involving activation or forward propagation fees. -/
structure Works : Prop where
  typed_pi {ι : Type} [Finite ι] {α : ι → Shape g}
      {x : ∀ i, E.Ω → (α i).Label}
      (h : ∀ i, M.Typed (α i) (x i)) :
    M.Typed (.pi α) (fun w r i => x i w r)
  typed_map {α β : Shape g} {x} (hx : M.Typed α x) (a : α.Hom β) :
    M.Typed β (fun w r => a (x w r))

  capacity (α x) (hx : M.Typed α x) (s t : ℝ) (h : s ≤ t) (τ : E.Trace) :
    τ.May (tap x t) (tap x s) ((t - s) * α.vol)

  dummy_rate (α) : E.rate (M.dummy α) = α.vol
  dummy_ht (α) : E.ht (M.dummy α) = 0
  dummy_typed (α) (z : E.Seat (M.dummy α)) : M.Typed α z.sym
  fuel_ht : E.ht M.fuel = 0

  translate (f α x) (hx : M.Typed α x) : M.Typed α (M.T f α x)
  symmetry (π : E.Perm) (f α x) (hx : M.Typed α x) :
    M.T (f.perm π) α (x ∘ π.act) = M.T f α x ∘ π.act
  known (f α x) (hx : M.Typed α x) (τ : E.Trace) :
    τ.Live (tap x + tap f.sym) (M.T f α x)
  linearity (f) {α β : Shape g} {x} (hx : M.Typed α x) (a : α.Hom β)
      (d : ℝ) (τ : E.Trace) :
    τ.May (tap
      ((M.T f β (fun w r => a (x w r))) - (fun w r => a (M.T f α x w r))) d)
      0

/-- Per-shape forward propagation. -/
def Forward (α : Shape g) (fee : ℝ) : Prop :=
  ∀ f x, M.Typed α x → ∀ t b (τ : E.Trace),
    τ.May (tap (M.T f α x) (t + b)) (tap x t + tap f.sym (M.delay * b))
      ((|t| + |b|) * fee)

def Active (α : Shape g) (fee : ℝ) : Prop :=
  ∀ (f : E.Seat M.fuel) (z : E.Seat (M.dummy α)), f.root ≠ z.root →
    α.vol ≤ (Trace.start {f.root, z.root}).H
      (tap z.sym + tap f.sym) (M.T f α z.sym) + fee

end Machine
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Expedition -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical

open OAI.NumberTheory.EllipticRank.Inv

/-- Expedition data. -/
structure Expedition (E : Env) (P : Palette) where
  machine : Machine E P.g
  place : P.K.V ↪ E.Place
  ports_eq (v) : P.K.hot v = E.port (some (place v))

  /-- Shared root; always held at zero. -/
  y : E.Root
  leak : ℝ
  Base : P.C.Slot → Type
  raw (s : P.C.Slot) : Station E.C (Base s)
  issue (s) (x : E.Seat (raw s)) : E.Ω → P.C.Sym s

namespace Expedition

variable {E : Env} {P : Palette} (D : Expedition E P)

def mode : Option P.K.V → E.Mode := Option.map D.place

lemma ports (v) : P.K.ports v = E.port (D.mode v) := by
  cases v
  · rfl
  · exact D.ports_eq _

def test {Ω : Type} (v : Option P.K.V) (T : Test (P.K.ports v) Ω) :
    Test (E.port (D.mode v)) Ω :=
  cast (congrArg (Test · Ω) (D.ports v)) T

/-- Remaining height budget on this trace. -/
def spent (τ : E.Trace) : ℝ :=
  (∑ r ∈ τ.roots, r.ht) - ∑ v, P.K.wt v * τ.earned (D.place v)

/-- Seats for a lot of fresh occurrences. -/
abbrev Fresh (l : SlotList P.C.Slot) := E.Batch fun i => D.raw (l.slot i)

def label (c : Ctx P.C.Sym) (x : D.Fresh c.toSlotList) : E.Ω → c.Ω :=
  fun w => c.symbols.symm (fun i => D.issue _ (x.seat i) w)

open scoped BigOperators

/-- Cash redemption against a final frame on a trace. -/
def Pay (τ : E.Trace) (G : Exact E.Ω) (d : Coupon P.C P.roll) (fee : ℝ) : Prop :=
  ∀ x, D.machine.Typed d.src x → τ.Live G x →
    ∀ z : D.Fresh d.noise.slots, Disjoint τ.roots z.roots →
      P.s.L * τ.H G x -
      2 * P.s.L * (𝔼 t, (τ.enlarge z.roots).H
        (G + tap z.sym)
        (fun w r => d.test t (x w r, D.label d.noise.ctx z w r))) -
      d.S - fee ≤ D.spent τ

/-- IPC hypotheses. -/
structure Ready : Prop where
  weights (v) : P.K.wt v = DeskTheory.wt E.K
  works : D.machine.Works
  forward (α : Shape P.g) (h : α.vol ≤ P.s.H) :
    D.machine.Forward α P.s.dust
  active (α : Shape P.g) (h : α.vol ≤ P.s.H) :
    D.machine.Active α (P.s.fee α.vol)

  y_ht : D.y.ht = 0
  leak_nn : 0 ≤ D.leak
  cost (s) : E.ht (D.raw s) ≤ P.cost s
  rate (s) : E.rate (D.raw s) = P.rate s
  issue_typed (k x) :
    D.machine.Typed (P.C.shape k) (D.issue (.key k) x)
  issue_perm (π : E.Perm) (h : π.root D.y = D.y) (s x) :
    D.issue s (x.perm π) = D.issue s x ∘ π.act
  issue_raw (s x) : ∃ r, x.sym = r ∘ D.issue s x
  issue_live (s x) (τ : E.Trace) :
    τ.Live (tap x.sym + tap D.y.sym) (D.issue s x)
  issue_price (s x) (t : ℝ) (τ : E.Trace) :
    τ.May (tap (D.issue s x) t) (tap x.sym t + tap D.y.sym) (|t| * P.s.dust)
  issue_leak (s x) (τ : E.Trace) :
    τ.May (tap (D.issue s x)) (tap x.sym + tap D.y.sym (-1)) D.leak
  absorb (k : P.C.Key) (x z : E.Seat (D.raw (.key k))) (f : E.Seat D.machine.fuel)
      (h : [D.y, x.root, z.root, f.root].Nodup) :
    (Trace.start {D.y, x.root, z.root, f.root}).H
      (tap D.y.sym + tap x.sym + tap z.sym + tap f.sym)
      (@Sub.sub (E.Ω → (P.C.shape k).Label) _ (D.issue (.key k) x)
        (D.machine.T f (P.C.shape k) (D.issue (.key k) z)))
      ≤ P.rate (.key k) + P.s.dust

  cash (l : SlotList (Coupon P.C P.roll)) (h : l.All P.accept) (len : (l.size : ℝ) ≤ P.s.H)
      (τ : E.Trace) (earned : ∀ v, 0 ≤ τ.earned v)
      (y : D.y ∈ τ.roots)
      (side : Exact E.Ω) (g : τ.Good (tap D.y.sym + side)) :
    D.Pay τ (tap D.y.sym + side) (Coupon.pi l.slot) (l.total fun d => P.s.fee d.src.vol)

/-- Price reading at one context on a trace with side test, given a base price. -/
def Reads (τ : E.Trace)
    (p : P.Table) (v : Option P.K.V) (side : Test (E.port (D.mode v)) E.Ω) (base : ℝ)
    (c : Ctx P.C.tokens.Sym) (x : E.Ω → c.Ω) : Prop :=
  ∀ s t,
    let T := widen (tap D.y.sym) + side + (D.test v (c.reveals s + t)).pull x
    τ.Valid (D.mode v) T ∧ p ⟨c, v, s, t⟩ = τ.q (D.mode v) T - base

def type : (s : P.C.tokens.Slot) → (E.Ω → P.C.tokens.Sym s) → Prop
  | .key k => D.machine.Typed k.shape
  | .aux _ => fun _ => True

structure Quote (m : P.Menu) (p : P.Table) : Prop where
  fresh (v : Option P.K.V) :
    ∃ (τ : E.Trace) (side : Test (E.port (D.mode v)) E.Ω),
      D.y ∈ τ.roots ∧
      τ.Valid (D.mode v) (widen (tap D.y.sym) + side) ∧
      (v = none → ∃ G : Exact E.Ω, side = widen G ∧ G.stamp 0 = G ∧
        τ.Good (tap D.y.sym + G) ∧
        τ.p (tap D.y.sym (-1) + G) ≤ -D.y.e + P.s.H * D.leak) ∧
      ∀ (c : Ctx P.C.Sym), m.fits (P.C.offer.ctx c).toSlotList →
        ∀ (z : D.Fresh c.toSlotList), Disjoint τ.roots z.roots →
          D.Reads (τ.enlarge z.roots) p v side (τ.q _ (widen (tap D.y.sym) + side))
            (P.C.offer.ctx c) (D.label c z)
  realization (v : Option P.K.V) (c : Ctx P.C.tokens.Sym) (h : m.fits c.toSlotList) :
    ∃ (τ : E.Trace) (side : Test (E.port (D.mode v)) E.Ω) (base : ℝ) (x : E.Ω → c.Ω),
      D.y ∈ τ.roots ∧
      (∀ i, D.type _ (c.sym i ∘ x)) ∧
      D.Reads τ p v side base c x ∧
      ∀ (b : Ctx P.C.Sym), m.fits ((P.C.offer.ctx b).prod c).toSlotList →
        ∀ (z : D.Fresh b.toSlotList), Disjoint τ.roots z.roots →
          D.Reads (τ.enlarge z.roots) p v side base
            ((P.C.offer.ctx b).prod c) (fun w => (D.label b z w, x w))

def extra : P.Extra := fun m => {p | D.Quote m p}

/- IPC target (proved in Bank): (D : Expedition E P) → D.Ready → Nonempty (P.Bank D.extra). -/

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end

/- OAI_NumberTheory_EllipticRank_IPC_Stage -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

/-- Typed label for one actual occurrence of a wallet slot. -/
structure Tag (D : Expedition E P) (s : P.W.Slot) where
  sig : E.Ω → P.W.Sym s
  /-- Raw seat location, if fresh. -/
  loc : E.Root
  /-- Extra serial number to distinguish occurrences even at identical signal. -/
  num : ℕ

/-- Label, slot bundled. -/
structure Ticket (D : Expedition E P) where
  slot : P.W.Slot
  tag : D.Tag slot

def Tag.ticket {s} (x : D.Tag s) : D.Ticket := ⟨s,x⟩

abbrev Ticket.sig (x : D.Ticket) := x.tag.sig
abbrev Ticket.loc (x : D.Ticket) := x.tag.loc

/-- Box of physical tickets. -/
abbrev Box (D : Expedition E P) := Finset D.Ticket

def tray (a : D.Box) (d : ℝ := 0) : Exact E.Ω :=
  ∑ x ∈ a, tap x.sig d

def sites (a : D.Box) : Finset E.Root := a.image Ticket.loc

def owned : P.W.Slot → Prop
  | .key t => ¬ t.Native
  | .aux _ => False

def typed : {s : P.W.Slot} → D.Tag s → Prop
  | .key k, x => D.machine.Typed k.shape x.sig
  | .aux _, _ => True

def buy (D : Expedition E P) (s : P.C.Slot) (x : E.Seat (D.raw s)) :
    D.Tag (P.supply.slot s) where
  sig w := P.supply.alphabet s (D.issue s x w)
  loc := x.root
  num := 0

def Ticket.Fresh (x : D.Ticket) : Prop :=
  ∃ s z, x = (D.buy s z).ticket

structure Supply (r : Finset E.Root) (a : D.Box) : Prop where
  fresh : ∀ x ∈ a, x.Fresh
  inj : Set.InjOn Ticket.loc (a : Set D.Ticket)
  dis : Disjoint r (sites a)

/-- A wallet state, or such state expanded with fresh supplies. -/
structure Stage (D : Expedition E P) where
  τ : E.Trace
  box : D.Box
  ink : ℝ

namespace Stage

variable (S : D.Stage)

def base (a : D.Box) : Exact E.Ω := tap D.y.sym + tray (S.box \ a)

def foot : Exact E.Ω := tap D.y.sym + tray S.box

def plus (a : D.Box) : D.Stage :=
  ⟨S.τ.enlarge (sites a), S.box ∪ a, S.ink + a.card⟩

/-- Expansion with any supply. -/
def Opens (T : D.Stage) : Prop :=
  ∃ a, Supply S.τ.roots a ∧ T = S.plus a

def shelf (t : P.Port) : ℕ := (S.box.filter fun x => x.slot = .key t).card

/-- Basic validity. -/
structure Safe : Prop where
  good : S.τ.Good S.foot
  y : D.y ∈ S.τ.roots
  typed : ∀ x ∈ S.box, typed x.tag
  sites : sites S.box ⊆ S.τ.roots

/-- Symmetry in equal-slot tickets. -/
def Symmetric : Prop :=
  ∀ s (x y : D.Tag s), x.ticket ∈ S.box → y.ticket ∈ S.box →
    ∃ π : E.Perm, π.root D.y = D.y ∧ S.τ.perm π = S.τ ∧
      x.sig ∘ π.act = y.sig ∧ y.sig ∘ π.act = x.sig ∧
      ∀ z ∈ S.box, z ≠ x.ticket → z ≠ y.ticket → z.sig ∘ π.act = z.sig

def slide (x : D.Ticket) (t : ℝ) : Exact E.Ω := S.base {x} + tap x.sig t

def Linear (x : D.Ticket) : Prop :=
  ∀ t, |t| ≤ 1 → S.τ.p (S.slide x t) ≤ t * wrate x.slot + werr x.slot

def Fueled (f : E.Seat D.machine.fuel) := S.τ.enlarge {f.root}

def Absorbs {t : P.Port} (x y : D.Tag (.key t)) : Prop :=
  ∀ (f : E.Seat D.machine.fuel), f.root ∉ S.τ.roots →
    (S.Fueled f).H (S.foot + tap f.sym)
      (@Sub.sub (E.Ω → t.shape.Label) _ x.sig (D.machine.T f t.shape y.sig)) ≤ t.stamp.rate + t.stamp.err

/-- Guarantees on a state, or its expansion. -/
structure Sound : Prop extends S.Safe where
  symm : S.Symmetric
  linear : ∀ x ∈ S.box, S.Linear x
  absorb {t : P.Port} (h : t.stamp.hero = false) {x y : D.Tag (.key t)}
    (hx : x.ticket ∈ S.box) (hy : y.ticket ∈ S.box) (ne : x.ticket ≠ y.ticket) :
    S.Absorbs x y
  ink : 0 ≤ S.ink
  earned (v) : 0 ≤ S.τ.earned v
  leak : S.τ.p (tap D.y.sym (-1) + tray S.box) ≤ -D.y.e + S.ink * D.leak

def Stored : Prop := ∀ x ∈ S.box, owned x.slot

structure State : Prop extends S.Sound where
  stored : S.Stored

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
end
end
end
