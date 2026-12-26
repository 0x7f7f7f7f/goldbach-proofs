import Mathlib.Algebra.MvPolynomial.Variables
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Chip_Book
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Mathlib.Data.EReal.Basic
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase03
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase04
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase13
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase14
import Mathlib.FieldTheory.IsAlgClosed.Basic

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Chip_Syntax -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set
open scoped RealInnerProductSpace

variable {X Y : Type}


/-- Shape of a split: new variable on B; remaining signal at `lo`. -/
structure Split (X : Type) where
  B : Book X
  lo : Pair X
  strict : lo.score < B.row.score

theorem Split.ext {x y : Split X}
    (h1 : x.B = y.B) (h2 : x.lo = y.lo) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

def Split.map (f : X → Y) (s : Split X) : Split Y :=
  ⟨s.B.map f, s.lo.map f, s.strict⟩

variable {S : Scene} {K R α β L : Type} [Field K] [Field L]

abbrev Signal (R L α : Type) [Field L] := MvPolynomial R (α → L)

def ofFun (f : α → L) : Signal R L α :=
  MvPolynomial.C f

def variableAt (r : R) : Signal R L α :=
  MvPolynomial.X r

def vars (z : Signal R L α) : Set R :=
  z.vars

/-- Additional form. Pairs and shapes may depend on an outer
steepness parameter n. -/
inductive Extra (S : Scene) (R L α : Type) [Field L] where
| tap (z : Signal R L α) (p : ℕ → Pair S.Site)
| split (r : R) (z : Signal R L α) (s : ℕ → Split S.Site)

def Extra.vars : Extra S R L α → Set R
| .tap z _ => Chip.vars z
| .split r z _ => insert r (Chip.vars z)

def signalPull (f : β → α) : Signal R L α →+* Signal R L β :=
  MvPolynomial.map (RingHom.pi (fun b => Pi.evalRingHom _ (f b)))

def Extra.pull (f : β → α) : Extra S R L α → Extra S R L β
| .tap z p => .tap (signalPull f z) p
| .split r z s => .split r (signalPull f z) s

abbrev Extras (S : Scene) (R L α : Type) [Field L] := Multiset (Extra S R L α)

def used (t : Extras S R L α) : Set R := ⋃ e ∈ t, e.vars

/-- A tap available from this Extra at the n-th level. -/
def Extra.Has (n : ℕ) (z : Signal R L α) (p : Pair S.Site) :
    Extra S R L α → Prop
| .tap w q => z = w ∧ p.Fits (q n)
| .split r w s =>
    (z = variableAt r ∧ ∃ q ∈ (s n).B.pairs, p.Fits q) ∨
    (z = w - variableAt r ∧ p.Fits (s n).lo)

def Has (t : Extras S R L α) (n : ℕ) (z : Signal R L α) (p : Pair S.Site) : Prop :=
  ∃ e ∈ t, e.Has n z p

def HasBook (t : Extras S R L α) (n : ℕ) (z : Signal R L α) (A : Book S.Site) : Prop :=
  ∀ p ∈ A.pairs, Has t n z p

/-- Moving core taps. -/
inductive Mix (u : ℝ) : Extras S R L α → Extras S R L α → Extras S R L α → Prop where
  | refl (x) : Mix u x x x
  | add {x y z x' y' z'} : Mix u x y z → Mix u x' y' z' →
      Mix u (x+x') (y+y') (z+z')
  | tap {z x y a b} :
      Mix u {.tap z (fun _ => ⟨S.core x,a⟩)}
            {.tap z (fun _ => ⟨S.core y,b⟩)}
            {.tap z (fun _ => ⟨S.core ((1-u)*x+u*y),(1-u)*a+u*b⟩)}

section Sensor

variable {m : Sensor K α}

def minus (S : Scene) (m : Sensor K α) : Pair S.Site :=
  ⟨S.core m.minus, m.band.b*m.size⟩

def plus (S : Scene) (m : Sensor K α) : Pair S.Site :=
  ⟨S.core m.plus, -(m.band.a*m.size)⟩

def sensorSplit (S : Scene) (hm : 0 < m.size) : Split S.Site where
  B := .single (minus S m)
  lo := plus S m
  strict := lt_trans (neg_lt_zero.mpr (mul_pos m.band.pos hm)) (mul_pos m.band.pos' hm)

def reading (v : K →+* L) (m : Sensor K α) : Signal R L α :=
  ofFun fun a => v (m.read a)

end Sensor

end OAI.NumberTheory.RankCircuits.Chip
end
end
end

/- OAI_NumberTheory_RankCircuits_Chip_Engine -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set Filter Spectrum MeasureTheory Momentum
open NumberField

variable {S : Scene}

/-- Tap bill: positive excess. -/
def tapBill (F : Frame S) (A : Book F.M) (p : Pair F.M) : ℝ :=
  ∫ k, max 0 (p.profile k - A.profile k) ∂Λ F.M

/-- Split bill: positive excess of the lower envelope. -/
def splitBill (F : Frame S) (A : Book F.M) (s : Split F.M) : ℝ :=
  ∫ k, max 0 (min (s.B.profile k) (s.lo.profile k) - A.profile k) ∂Λ F.M

/-- Siting condition for tap bills. -/
structure TapGood (F : Frame S) (A : Book F.M) (p : Pair F.M) : Prop where
  site : p.site ∈ A.sites
  low : p.score < A.row.score

/-- Siting options for split bills. -/
def SplitSites (F : Frame S) (A : Book F.M) (s : Split F.M) : Prop :=
  s.lo.site ∈ A.sites ∨
    s.B.sites = A.sites ∨
    ∃ a b c : ℝ, a < b ∧ b < c ∧
      A.sites = {Scene.xy b 0} ∧
      s.B.sites = {Scene.xy b 0,Scene.xy a 0} ∧
      s.lo.site = Scene.xy c 0

structure SplitGood (F : Frame S) (A : Book F.M) (s : Split F.M) : Prop where
  fits : A.Fits s.B
  low : s.lo.score < A.row.score
  sites : SplitSites F A s
  bounded : ∃ C : ℝ, ∀ k, min (s.B.profile k) (s.lo.profile k) - A.profile k ≤ C

/-- Bound in the n-limit. -/
def AtMost (x : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x n ≤ b + ε

variable {R K α L : Type} [Field K] [NormedField L]

/-- Elementary free-tap rules at pointwise levels. -/
inductive Free (c : Config S K α) (t : Extras S R L α) (n : ℕ) :
    Signal R L α → Pair S.Site → Prop
  | weaken {z p} : Has t n z p → Free c t n z p
  | held {p : Pair S.Site} {f : α → L} :
      c.Holds p.site f → (∀ a, ‖f a‖ ≤ Real.exp (-p.score)) → Free c t n (ofFun f) p
  | sub {z w p} : Has t n z p → Has t n w p → Free c t n (z - w) p
  | mul {z w x a b} :
      Has t n z ⟨x,a⟩ → Has t n w ⟨x,b⟩ → Free c t n (z*w) ⟨x,a+b⟩
  | bridge {z x y a b u d} :
      Has t n z ⟨S.core x,a⟩ → Has t n z ⟨S.core y,b⟩ →
      u ∈ Ioo (0 : ℝ) 1 → d < (1-u)*a+u*b →
      Free c t n z ⟨S.core ((1-u)*x+u*y),d⟩
  | root {z x a b} (k : ℕ) (hk : 0 < k) :
      Has t n z ⟨x,b⟩ → Has t n (z^k) ⟨x,k*a⟩ → Free c t n z ⟨x,a⟩

/-- Single-chip cost system. -/
structure Engine (S : Scene) (R : Type) (v : K →+* L) where
  cost {α : Type} [Finite α] [Nonempty α]
    (c : Config S K α) (t : Extras S R L α) : EReal
  prod {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β]
    {d : Config S K β} (hd : d.Good) {w}
    (h : Disjoint (used t) (used w))
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost (c.prod d) (t.map (Extra.pull Prod.fst) + w.map (Extra.pull Prod.snd)) = ↑(f+g)
  pull {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {β : Type} [Finite β] [Nonempty β] (e : β ≃ α) :
    cost (Config.pull e c) (t.map (Extra.pull e)) = cost c t
  mono {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {d} (hd : Config.Good d) :
    cost c t ≤ cost (c+d) t
  mono_tap {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (z p) : cost c t ≤ cost c (t + {.tap z p})
  mono_split {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (r z s) (hr : r ∉ used t) (hz : r ∉ vars z) :
    cost c t ≤ cost c (t + {.split r z s})
  free {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {x : S.Site} {B : Type} {f : α → B} (h : c.Holds x f) :
    cost (c + Config.record x f) t = cost c t
  convex {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {d e : Config S K α} (hd : d.Good) (he : e.Good) {w u}
    {x : ℝ} (hx : x ∈ Icc 0 1)
    (h : Config.Mix x c d e) (h' : Mix x t w u)
    (f g : ℝ) (hf : cost c t = f) (hg : cost d w = g) :
    cost e u ≤ ↑((1-x)*f+x*g)
  move {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {x y : S.Site} {d} (h : Scene.Step x y d) {B : Type} (f : α → B) :
    cost (c + Config.record y f) t ≤ cost (c + Config.record x f) t + ↑(d * Config.rangeLog f)
  copy {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (F : Frame S) {s r : Finset F.M} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ x ∈ s, c.Holds (F.site x) f) :
    cost (c + ∑ x ∈ r, Config.record (F.site x) f) t ≤
      cost c t + ↑((gwidth r - gwidth s) * Config.rangeLog f)
  mask_zero {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (b f x) :
    cost (c + Config.mask b f x 0) t = cost (c + Config.record (S.core x) f) t
  bit {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (z : α → Bool) (b : Band) (x d : ℝ) (hd : 0 < d) :
    cost (c + Config.record (S.core (x+d)) z) t ≤
      cost (c + Config.mask b (fun i => if z i then 1 else 0) x d) t +
        ↑(2*d * Real.log ((2*b.a+b.b)/(b.a+b.b)))
  sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size) (r : R) (hr : r ∉ used t) :
    cost (c + Config.sensor m) t =
      cost c (t + {.split r (reading v m) (fun _ => sensorSplit S hm)})
  free_sensor {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {m : Sensor K α} (hm : 0 < m.size)
    (z : Signal R L α)
    (h : ∀ᶠ n in atTop, Has t n z (minus S m) ∧ Has t n (reading v m - z) (plus S m)) :
    cost (c + Config.sensor m) t = cost c t
  free_tap {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {z} {p : ℕ → Pair S.Site} (h : ∀ᶠ n in atTop, Free c t n z (p n)) :
    cost c (t + {.tap z p}) = cost c t
  tap {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    {z} (F : Frame S) (A : ℕ → Book F.M) (p : ℕ → Pair F.M)
    (h : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ HasBook t n z ((A n).map F.site))
    (b : ℝ) (hb : AtMost (fun n => tapBill F (A n) (p n)) b) :
    cost c (t + {.tap z (fun n => (p n).map F.site)}) ≤ cost c t + b
  split {α : Type} [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Good) {t}
    (r z) (hr : r ∉ used t) (hz : r ∉ vars z)
    (F : Frame S) (A : ℕ → Book F.M) (s : ℕ → Split F.M)
    (h : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ HasBook t n z ((A n).map F.site))
    (hb : AtMost (fun n => splitBill F (A n) (s n)) 0) :
    cost c (t + {.split r z (fun n => (s n).map F.site)}) = cost c t

end OAI.NumberTheory.RankCircuits.Chip
end
end
end

/- OAI_NumberTheory_RankCircuits_Chip_Interface -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

variable {S : Scene} {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- Agreement between engines and costs. -/
def Agree (C : Config.Costs S K) (v : FinEmb K p) : Prop :=
  ∀ (R : Type) [Infinite R], ∃ (I : Type 1) (eng : I → Engine S R v) (E : Mean I),
    ∀ {α : Type} [Finite α] [Nonempty α] (c : Config S K α), c.Valid →
    ∃ f : I → ℝ, (∀ i, (eng i).cost c 0 = f i) ∧
      Mean.Bounded f ∧ C.cost (.fin ⟨p,v⟩) c = E.avg f

end OAI.NumberTheory.RankCircuits.Chip
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Graft -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Blocking clock ticks. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField

namespace Clock

def drop : ℕ → Clock → Clock
  | 0 => id
  | n+1 => fun s => drop n s.rest

def graft : ℕ → Clock → Clock → Clock
  | 0 => fun _ t => t
  | n+1 => fun s t => cons s.now (graft n s.rest t)

def Short {A : Type*} (n : ℕ) (f : Clock → A) : Prop :=
  ∀ s t, (∀ i, i < n → s i = t i) → f s = f t

variable (n : ℕ) (s t : Clock)

lemma drop_apply (i) : drop n s i = s (i+n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih s.rest

@[simp] lemma drop_add : drop n (s+t) = drop n s + drop n t := by ext; simp [drop_apply]
@[simp] lemma drop_sub : drop n (s-t) = drop n s - drop n t := by ext; simp [drop_apply]
@[simp] lemma drop_smul (r : ℝ) : drop n (r • s) = r • drop n s := by ext; simp [drop_apply]

lemma drop_nonneg {s} (h : 0 ≤ s) : 0 ≤ drop n s := by simpa [Pi.le_def,drop_apply] using (show ∀ i, _ from fun i => h (i+n))

@[simp] lemma drop_graft : drop n (graft n s t) = t := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih s.rest

lemma graft_lt {i} (h : i < n) : graft n s t i = s i := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih s.rest (Nat.lt_of_succ_lt_succ h)

lemma graft_nonneg {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ graft n s t := by
  induction n generalizing s with
  | zero => exact ht
  | succ n ih =>
    have h := (parts_nonneg s).mp hs
    exact (parts_nonneg _).mpr ⟨h.1,ih h.2⟩

variable {n} {A : Type*} {f : Clock → A}

lemma Short.graft_eq (h : Short n f) : f (graft n s t) = f s :=
  h _ _ fun _ l => graft_lt n s t l

lemma Short.light (h : Short n f) : Light f := by
  induction n generalizing f with
  | zero =>
    have e : f = fun _ => f 0 := funext fun _ => h _ _ (fun i l => by omega)
    rw [e]
    exact .const _
  | succ n ih =>
    refine .step fun t => ih fun s u a => h _ _ ?_
    rintro (_|i) l
    · rfl
    · exact a _ (Nat.lt_of_succ_lt_succ l)

lemma Light.drop (h : Light f) (n) : Light (fun s => f (Clock.drop n s)) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.tail

lemma horizon_graft (n) {p : Clock → Prop} :
    (∀ᶠ s in horizon, p s) ↔ ∀ᶠ s in horizon, ∀ᶠ t in horizon, p (graft n s t) := by
  induction n generalizing p with
  | zero => simp [graft]
  | succ n ih =>
    rw [horizon_cons, horizon_cons (p := fun s => ∀ᶠ t in _, p (graft (n+1) s t))]
    exact eventually_congr (.of_forall fun _ => ih)

lemma tendsto_graft [TopologicalSpace A] {g : Clock → A} {a : A}
    (h : ∀ᶠ s in horizon, Tendsto (fun t => f (graft n s t)) horizon (𝓝 (g s)))
    (ha : Tendsto g horizon (𝓝 a)) :
    Tendsto f horizon (𝓝 a) := by
  apply tendsto_nhds.mpr
  intro U hou m
  exact (horizon_graft n).mpr ((h.and (ha.eventually (hou.mem_nhds m))).mono fun _ k =>
    k.1.eventually (hou.mem_nhds k.2))

end Clock
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice_Operations -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Site maps and scaling
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

variable {X : Type} [Finite X]

section

variable {S' : Type} (f : S' → S)

def pull : QPrice S' v na k where
  val L := p.val (L.map f)
  val_eq_bot := p.val_eq_bot
  val_tmul := by intros; rw [Layout.map_prod, p.val_tmul]
  val_smul := by intros; rw [p.val_smul]
  mono_kernel hf hi h :=
    p.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f) hi h
  binary s hs := by
    classical
    obtain ⟨c,h⟩ := p.binary (s.image f) (hs.image f)
    refine ⟨c, fun L hL => h (L.map f) ?_⟩
    rw [L.supp_map, Finset.coe_image]
    exact Set.image_mono hL

lemma pull_val (L : Layout S' X) (T) : (p.pull f).val L T = p.val (L.map f) T := rfl

lemma pull_real (L : Layout S' X) (T) : (p.pull f).real L T = p.real (L.map f) T := rfl

lemma pull_width [DecidableEq S] (s : Finset S') :
    (p.pull f).width s = p.width (s.image f) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Finset.image_empty, width_empty, width_empty]
  have : Nonempty (↥s) := hs.to_subtype
  rw [← mul_left_inj' (Real.log_pos (show (1:ℝ) < Fintype.card Bool by simp)).ne',
    ← WithBot.coe_eq_coe, ← val_shared, pull_val, ← push_shared]
  refine p.val_uniform (hs.image f) _ (fun a i j => ⟨?_, ?_⟩)
  · intro h ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact h b rfl ⟨b,hb⟩ rfl
  · intro e b hb c hc
    subst b
    exact e (Finset.mem_image.mpr ⟨_,c.property,hb⟩)

lemma pull_dist (a b : S') : (p.pull f).dist a b = p.dist (f a) (f b) := by
  classical
  simp [dist_eq, pull_width]

end

section

variable {r : ℝ}

def scale (hr : 0 ≤ r) : QPrice S v na (r*k) where
  val L T := scaleBot r (p.val L T)
  val_eq_bot := scaleBot_eq_bot.trans p.val_eq_bot
  val_tmul := by intros; rw [p.val_tmul, scaleBot_add]
  val_smul := by intros; rw [p.val_smul, scaleBot_add, scaleBot_scaleBot]
  mono_kernel hf hi h := scaleBot_mono hr (p.mono_kernel hf hi h)
  binary s hs := by
    obtain ⟨c,h⟩ := p.binary s hs
    refine ⟨r*c, fun L hL T U => ?_⟩
    rw [← scaleBot_coe, ← (scaleBot_mono hr).map_max, ← scaleBot_add]
    exact scaleBot_mono hr (h L hL T U)

variable (hr : 0 ≤ r)

lemma scale_val (L : Layout S X) (T) :
    (p.scale hr).val L T = scaleBot r (p.val L T) := rfl

lemma scale_real (L : Layout S X) (T) :
    (p.scale hr).real L T = r * p.real L T := by
  unfold real
  rw [scale_val]
  cases p.val L T
  · exact (mul_zero _).symm
  · rfl

lemma scale_width (s : Finset S) : (p.scale hr).width s = r * p.width s := by
  unfold width
  rw [scale_real, mul_div_assoc]

lemma scale_dist (a b : S) : (p.scale hr).dist a b = r * p.dist a b := p.scale_width hr _

end

end OAI.NumberTheory.RankCircuits.QPrice
end
end
end

/- OAI_NumberTheory_RankCircuits_QPrice -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
end

/- OAI_NumberTheory_RankCircuits_Aero_Asset -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Assets -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

/-- Unscored device. -/
abbrev baseDev {S X A : Type} (L : Layout S X) (f : X → A) :
    Device S A where
  X := X
  loc := L
  w := fun _ => 0
  isScore := .const _ _
  val := f

/-- QPrice with an extension to devices. -/
structure Market (S K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  na : Bool
  k : ℝ
  q : QPrice S v na k
  worth : Device S K → EReal
  base {X} [Finite X] (L : Layout S X) (f) :
    worth (baseDev L f) = embedBot (q.val L f)
  prod (D E) : worth (D.prod E) = worth D + worth E
  bonus (D c) : worth (D.bonus c) = worth D + c
  iso {D E} (e : D.X ≃ E.X) (h : D.loc.Local E.loc e)
    (hv : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) :
    worth D = worth E

  kernel {A X Y} [AddCommMonoid A] [Module K A] [Fintype X] [Fintype Y]
    {L : Layout S X} {M : Layout S Y} {f : X → A} {g : Y → A}
    (G : X × Y → K) (hp : (L.prod M).Pure G)
    (hc : ∀ x, ColumnBound v na 1 (fun y => G (x,y)))
    (hg : ∀ y, g y = ∑ x, G (x,y) • f x)
    (R : Reader S K A) :
    worth (read R (baseDev M g)) ≤ worth (read R (baseDev L f))

variable {S K A : Type} [Field K] (P : Market S K)

/-- Implementation: quotient by contextual value. The floor records the order
and the evaluation maps. -/
structure Floor (P : Market S K) (A : Type) [AddCommMonoid A] [Module K A] where
  carrier : Type 1
  [order : PartialOrder carrier]
  mint : Device S A → carrier
  run : Reader S K A → carrier → EReal
  onto : Function.Surjective mint
  formula (R D) : run R (mint D) = P.worth (read R D)
  le {x y} : x ≤ y ↔ ∀ R, run R x ≤ run R y

def venue (P : Market S K) (A : Type) [AddCommMonoid A] [Module K A] : Floor P A := {
  carrier := Set.range fun D : Device S A => fun R => P.worth (read R D)
  mint D := ⟨_,D,rfl⟩
  run R x := x.1 R
  onto := by rintro ⟨_,D,rfl⟩; exact ⟨_,rfl⟩
  formula _ _ := rfl
  le := Iff.rfl
}

/-- Asset: a device, retaining only its contextual prices. -/
def Asset (P : Market S K) (A : Type) [AddCommMonoid A] [Module K A] : Type 1 :=
  (venue P A).carrier

section
variable [AddCommMonoid A] [Module K A]

instance : PartialOrder (Asset P A) := (venue P A).order

/-- Value as paired with a reader. -/
def run {P : Market S K} (R : Reader S K A) (x : Asset P A) : EReal :=
  (venue P A).run R x

/-- The asset as represented by this device. -/
def mint (D : Device S A) : Asset P A :=
  (venue P A).mint D

@[simp] lemma run_mint (R : Reader S K A) (D) :
    run R (mint P D) = P.worth (read R D) := (venue P A).formula R D

lemma mint_surj : Function.Surjective (mint P (A := A)) := (venue P A).onto

variable {P}

lemma mint_ind {motive : Asset P A → Prop} (x : Asset P A)
    (mint : ∀ D, motive (mint P D)) : motive x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  exact mint D

def Asset.dev (x : Asset P A) := (mint_surj P x).choose

@[simp] lemma mint_dev (x : Asset P A) : mint P x.dev = x := (mint_surj P x).choose_spec

lemma asset_ext {x y : Asset P A} (h : ∀ R, run R x = run R y) : x = y :=
  le_antisymm ((venue P A).le.mpr fun r => (h r).le) ((venue P A).le.mpr fun r => (h r).ge)

lemma asset_le {x y : Asset P A} (h : ∀ R, run R x ≤ run R y) : x ≤ y := (venue P A).le.mpr h

lemma run_le_run (R : Reader S K A) {x y : Asset P A} (h : x ≤ y) :
    run R x ≤ run R y := (venue P A).le.mp h R

lemma mint_eq {D E : Device S A} (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e)
    (hv : ∀ x, D.val x = E.val (e x))
    (hw : ∀ x, D.w x = E.w (e x)) : mint P D = mint P E := by
  apply asset_ext
  intro R
  rw [run_mint,run_mint]
  refine P.iso (.prodCongr (.refl _) e) (fun s _ _ h => ⟨h.1,hl s h.2⟩) ?_ ?_
  · simp [hv]
  · simp [hw]

/-- Evaluate via linear functional. -/
def charge (L : A →ₗ[K] K) : Asset P A →o EReal :=
  ⟨run (Device.pure L), fun _ _ => run_le_run _⟩

lemma charge_mint (L : A →ₗ[K] K) (D) :
    charge L (mint P D) = P.worth (D.map L) := by
  change run (Device.pure L) (mint P D) = _
  rw [run_mint]
  exact P.iso (.punitProd D.X) (fun _ _ _ h => h.2) (fun _ => rfl)
    (fun _ => zero_add _)

end

variable [CommSemiring A] [Algebra K A]

private lemma mint_comm (D E : Device S A) :
    mint P (D.prod E) = mint P (E.prod D) :=
  mint_eq (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => add_comm ..)

lemma run_extend (R : Reader S K A) (D E) :
    run R (mint P (D.prod E)) = run (extend R D) (mint P E) := by
  rw [run_mint,run_mint]
  exact P.iso (Equiv.prodAssoc ..).symm
    (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
    (fun _ => rfl) (fun _ => (add_assoc ..).symm)

private lemma mint_congr {D E D' E' : Device S A}
    (h : mint P D = mint P D') (g : mint P E = mint P E') :
    mint P (D.prod E) = mint P (D'.prod E') := by
  apply asset_ext
  intro R
  rw [run_extend, g, ← run_extend, mint_comm _ D, mint_comm _ D',
    run_extend, run_extend, h]


instance : Zero (Asset P A) := ⟨mint P (Device.pure 1)⟩
instance : Add (Asset P A) := ⟨fun x y => mint P (x.dev.prod y.dev)⟩

@[simp] lemma mint_zero : mint P (Device.pure (1:A)) = 0 := rfl
@[simp] lemma mint_prod (D E : Device S A) :
    mint P (D.prod E) = mint P D + mint P E :=
  (mint_congr P (mint_dev _) (mint_dev _)).symm

instance : AddCommMonoid (Asset P A) := {
  nsmul := nsmulRec
  zero_add x := by
    induction x using mint_ind with | mint D =>
    rw [← mint_zero,← mint_prod]
    exact mint_eq (.punitProd _) (fun _ _ _ h => h.2)
      (fun _ => one_mul _) (fun _ => zero_add _)
  , add_zero x := by
    induction x using mint_ind with | mint D =>
    rw [← mint_zero,← mint_prod]
    exact mint_eq (.prodPUnit _) (fun _ _ _ h => h.1)
      (fun _ => mul_one _) (fun _ => add_zero _)
  , add_comm x y := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    simpa using mint_comm P D E

  , add_assoc x y z := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    obtain ⟨F,rfl⟩ := mint_surj P z
    simp only [← mint_prod]
    exact mint_eq (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
      (fun _ => mul_assoc ..) (fun _ => add_assoc ..)
}

lemma run_mint_add (R : Reader S K A) (D) (x : Asset P A) :
    run R (mint P D + x) = run (extend R D) x := by
  obtain ⟨E,rfl⟩ := mint_surj P x
  rw [← mint_prod, run_extend]

instance : IsOrderedAddMonoid (Asset P A) :=
  { add_le_add_left x y h z := by
        obtain ⟨D,rfl⟩ := mint_surj P z
        apply asset_le
        intro R
        rw [add_comm x,add_comm y,run_mint_add,run_mint_add]
        exact run_le_run _ h }


@[simp] lemma mint_pi {I : Type} [Fintype I] (D : I → Device S A) :
    mint P (Device.pi D) = ∑ i, mint P (D i) := by
  rcases isEmpty_or_nonempty I with h|⟨⟨i⟩⟩
  · rw [Finset.univ_eq_empty,Finset.sum_empty,← mint_zero]
    exact mint_eq (Equiv.ofUnique ..) (fun _ _ _ _ => trivial) (by simp) (by simp)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← mint_pi (fun j : {j // j ≠ i} => D j),
    ← mint_prod]
  exact mint_eq (.piSplitAt i (fun j => (D j).X)) (fun _ _ _ h => ⟨h i,fun j => h j⟩)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)

variable {P}

/-- Cash. -/
def coin : ℝ →+ Asset P A where
  toFun c := mint P ((Device.pure 1).bonus c)
  map_zero' := by
    rw [← mint_zero]
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => add_zero _)
  map_add' c d := by
    rw [← mint_prod]
    exact mint_eq (Equiv.prodPUnit _).symm (fun _ _ _ _ => ⟨trivial,trivial⟩)
      (fun _ => (one_mul _).symm) (by simp)

lemma mint_bonus (D : Device S A) (c) :
    mint P (D.bonus c) = mint P D + coin c := by
  change _ = _ + mint P _
  rw [← mint_prod]
  exact mint_eq (Equiv.prodPUnit _).symm (fun _ _ _ h => ⟨h,trivial⟩)
    (fun _ => (mul_one _).symm) (fun _ => congrArg (_ + ·) (zero_add _).symm)


@[simp] lemma run_coin (R : Reader S K A) (x : Asset P A) (c) :
    run R (x + coin c) = run R x + c := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [← mint_bonus,run_mint,run_mint,← P.bonus]
  exact P.iso (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => (add_assoc ..).symm)

@[simp] lemma charge_coin (L : A →ₗ[K] K) (x : Asset P A) (c) :
    charge L (x + coin c) = charge L x + c :=
  run_coin ..

lemma coin_mono : Monotone (coin (P := P) (A := A)) := by
  intro c d h
  apply asset_le
  intro R
  rw [← zero_add (coin c), ← zero_add (coin d), run_coin, run_coin]
  exact add_le_add le_rfl (EReal.coe_le_coe h)

lemma coin_move {x y : Asset P A} (c : ℝ) :
    x + coin c ≤ y ↔ x ≤ y + coin (-c) := by
  constructor
  · intro h
    simpa [add_assoc, ← map_add] using add_le_add_left h (coin (-c))
  intro h
  simpa [add_assoc, ← map_add] using add_le_add_left h (coin c)

lemma coin_cancel {x y : Asset P A} (c : ℝ) :
    x + coin c ≤ y + coin c ↔ x ≤ y := by rw [coin_move]; simp [add_assoc, ← map_add]

end OAI.NumberTheory.RankCircuits.Aero
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Plain -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Market of a QPrice -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Blunt
variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)

/-- Dummy extension of worth. -/
def value (D : Device S K) : EReal :=
  if _ : Finite D.X then embedBot (p.val D.loc D.val) + ((⨅ x, D.w x) : ℝ)
  else ⊥

lemma finite (D : Device S K) [Finite D.X] :
    value p D = embedBot (p.val D.loc D.val) + ((⨅ x, D.w x) : ℝ) := dite_eq_left (by infer_instance)

lemma infinite (D : Device S K) [Infinite D.X] :
    value p D = ⊥ := dite_eq_right (fun h => @not_finite D.X _ h)


lemma priced (D : Device S K) [Finite D.X] (c : ℝ)
    (h : Nonempty D.X → ∃ x, D.w x = c ∧ ∀ y, c ≤ D.w y) :
    value p D = embedBot (p.val D.loc D.val) + c := by
  rw [finite]
  rcases isEmpty_or_nonempty D.X with hh | hh
  · rw [show D.val = 0 from Subsingleton.elim .., p.val_zero]; simp
  obtain ⟨x,rfl,hx⟩ := h hh
  rw [show (⨅ y, D.w y) = D.w x from
    le_antisymm (ciInf_le (Set.finite_range _).bddBelow x) (le_ciInf hx)]

lemma empty (D : Device S K) [IsEmpty D.X] : value p D = ⊥ := by
  rw [finite, show D.val = 0 from Subsingleton.elim .., p.val_zero]
  simp

lemma value_prod (D E : Device S K) : value p (D.prod E) = value p D + value p E := by
  cases isEmpty_or_nonempty D.X
  · rw [empty,empty]; simp
  cases isEmpty_or_nonempty E.X
  · rw [empty, empty _ E]; simp
  rcases finite_or_infinite D.X with _ | _
  swap; · rw [infinite,infinite]; simp
  rcases finite_or_infinite E.X with _ | _
  swap; · rw [infinite,infinite _ E]; simp
  obtain ⟨x,hx⟩ := Finite.exists_min D.w
  obtain ⟨y,hy⟩ := Finite.exists_min E.w
  rw [priced p D _ (fun _ => ⟨_,rfl,hx⟩), priced p E _ (fun _ => ⟨_,rfl,hy⟩),
    priced p _ (D.w x + E.w y)]

  · change embedBot (p.val _ (tmul D.val E.val)) + _ = _
    rw [p.val_tmul,map_add,EReal.coe_add,add_add_add_comm]
  · exact fun _ => ⟨(x,y),rfl, fun _ => add_le_add (hx _) (hy _)⟩

lemma value_bonus (D : Device S K) (c) : value p (D.bonus c) = value p D + c := by
  cases isEmpty_or_nonempty D.X
  · rw [empty,empty]; simp
  rcases finite_or_infinite D.X with _ | _
  swap; · rw [infinite,infinite]; simp
  obtain ⟨x,hx⟩ := Finite.exists_min D.w
  rw [priced p D _ (fun _ => ⟨_,rfl,hx⟩), priced p _ (D.w x+c), EReal.coe_add, ← add_assoc]
  · exact fun _ => ⟨x,rfl, fun _ => add_le_add (hx _) le_rfl⟩


lemma value_read {A : Type} [AddCommMonoid A] [Module K A]
    (R : Reader S K A) [Finite R.X] {X} [Finite X] (L : Layout S X) (f : X → A) :
    value p (read R (baseDev L f)) =
      embedBot (p.val (R.loc.prod L) (fun y => R.val y.1 (f y.2))) +
      ((⨅ x, R.w x) : ℝ) := by
  apply priced
  rintro ⟨r,x⟩
  have : Nonempty R.X := ⟨r⟩
  obtain ⟨i,hi⟩ := Finite.exists_min R.w
  have b := (Set.finite_range R.w).bddBelow
  exact ⟨(i,x), by simp; exact le_antisymm (le_ciInf hi) (ciInf_le b _), by simp; exact fun _ _ => ciInf_le b _⟩

end Blunt
open Blunt

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

/-- Plain market attached to a QPrice. -/
def plain (p : QPrice S v na k) : Market S K where
  v := v
  na := na
  k := k
  q := p
  worth := value p
  prod := value_prod p
  bonus := value_bonus p
  iso {D E} e h hv hw := by
    rcases finite_or_infinite D.X with _ | _
    · have := Finite.of_equiv _ e
      rw [Blunt.finite,Blunt.finite,p.val_equiv e h hv]
      simp_rw [hw,e.iInf_comp]
    · have := Infinite.of_injective e e.injective
      rw [infinite,infinite]
  base L f := by
    rw [priced p _ 0 (fun ⟨x⟩ => ⟨x,rfl,fun _ => le_rfl⟩), EReal.coe_zero,add_zero]
  kernel := by
    intro A X Y _ _ _ _ L M f g G hp hc hg R
    cases isEmpty_or_nonempty Y
    · rw [empty]; exact bot_le
    rcases finite_or_infinite R.X with _ | _
    swap; · rw [infinite]; exact bot_le
    let := Fintype.ofFinite R.X
    rw [value_read,value_read]
    refine add_le_add (embedBot_le.mpr (p.mono_kernel (Layout.Pure.mul
      (Layout.pure_eq (M := R.loc) (f := fun a => a.1.1) (g := fun a => a.2.1)
        (by exact fun _ _ _ h => h.1.1) (by exact fun _ _ _ h => h.2.1))
      (hp.pull (f := fun a => (a.1.2,a.2.2)) (by exact fun _ _ _ h => ⟨h.1.2,h.2.2⟩))) ?_ ?_)) le_rfl

    · intro x
      specialize hc x.2
      simp only [ColumnBound,Fintype.sum_prod_type_right] at *
      split at * <;> simp [*,apply_ite v]
      intro a b; split; exact hc _; exact zero_le_one
    · simp [Fintype.sum_prod_type_right,hg,mul_comm]
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Issue -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Maps, stocks and scalar supply -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A B C : Type} [Field K] {P : Market S K}
variable [CommSemiring A] [Algebra K A] [CommSemiring B] [Algebra K B]
variable [CommSemiring C] [Algebra K C]

section
variable (g : A →ₐ[K] B)

def on (x : Asset P A) : Asset P B := mint P (x.dev.map g)

private lemma run_on (R) (x : Asset P A) :
    run R (on g x) = run (R.map fun l => l.comp g.toLinearMap) x :=
  calc
    _ = run (R.map fun l => l.comp g.toLinearMap) (mint P x.dev) := by
      rw [on,run_mint,run_mint]
      rfl
    _ = _ := by rw [mint_dev]

private lemma on_mint (D) :
    on g (mint P D) = mint P (D.map g) := by
  apply asset_ext
  intro R
  rw [run_on,run_mint,run_mint]
  rfl

/-- Mapping signal algebras. -/
def issue : Asset P A →+o Asset P B where
  toFun := on g
  monotone' := fun _ _ h => asset_le fun R => by
    rw [run_on,run_on]
    exact run_le_run _ h
  map_zero' := by
    rw [← mint_zero,on_mint,← mint_zero]
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => map_one g) (fun _ => rfl)
  map_add' x y := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    rw [← mint_prod, on_mint, on_mint, on_mint, ← mint_prod]
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => map_mul g ..) (fun _ => rfl)

@[simp] lemma issue_mint (D) :
    issue g (mint P D) = mint P (D.map g) :=
  on_mint ..


lemma issue_issue (h : B →ₐ[K] C) (x : Asset P A) :
    issue h (issue g x) = issue (h.comp g) x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  simp only [issue_mint]
  rfl

@[simp] lemma issue_coin (c) :
    issue (P := P) g (coin c) = coin c := by
  change issue g (mint P _) = mint P _
  rw [issue_mint]
  exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => map_one g) (fun _ => rfl)

lemma charge_issue (L) (x : Asset P A) :
    charge L (issue g x) = charge (L.comp g.toLinearMap) x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [issue_mint,charge_mint,charge_mint]
  rfl

end

lemma run_scalar (R : Reader S K A) (D : Device S K) :
    run R (mint P (D.map (algebraMap K A))) = run (P := P) R 0 + P.worth D := by
  rw [← mint_zero, run_mint, run_mint, ← P.prod]
  refine P.iso (.prodCongr (Equiv.prodPUnit _).symm (.refl _))
    (fun _ _ _ h => ⟨⟨h.1,trivial⟩,h.2⟩) ?_ ?_
  · intro p
    change (R.val p.1) ((algebraMap K A) (D.val p.2)) = _ * D.val p.2
    rw [Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,mul_comm]
    rfl
  · simp


lemma scalar_eq (A : Type) [CommSemiring A] [Algebra K A] {D : Device S K}
    {c : ℝ} (h : P.worth D = c) :
    mint P (D.map (algebraMap K A)) = coin c :=
  asset_ext fun R => by rw [run_scalar,h,← zero_add (coin c),run_coin]

lemma scalar_le (A : Type) [CommSemiring A] [Algebra K A] {D : Device S K}
    {c : ℝ} (h : P.worth D ≤ c) :
    mint P (D.map (algebraMap K A)) ≤ coin c :=
  asset_le fun R => by
    rw [run_scalar,← zero_add (coin c),run_coin]
    gcongr

/-- An asset the owner can freely copy and erase. -/
structure Stock (x : Asset P A) : Prop where
  pos : 0 ≤ x
  clone : x + x ≤ x

variable {x y z : Asset P A}

lemma stock_zero : Stock (0 : Asset P A) := ⟨le_rfl,(zero_add _).le⟩

lemma Stock.add (hx : Stock x) (hy : Stock y) : Stock (x+y) :=
  ⟨add_nonneg hx.pos hy.pos, by rw [add_add_add_comm]; exact add_le_add hx.clone hy.clone⟩

lemma Stock.issue (hx : Stock x) (g : A →ₐ[K] B) : Stock (issue g x) :=
  ⟨by simpa using OrderHomClass.monotone (Aero.issue g) hx.pos,
   by simpa using OrderHomClass.monotone (Aero.issue g) hx.clone⟩


lemma Stock.combine (hx : Stock x) (hy : y ≤ x) (hz : z ≤ x) : y + z ≤ x :=
  (add_le_add hy hz).trans hx.clone

lemma Stock.free (hx : Stock x) (hy : Stock y) (hs : y ≤ x) : x + y = x :=
  le_antisymm (hx.combine le_rfl hs) (le_add_of_nonneg_right hy.pos)

variable {I : Type*} {s : Finset I} {f : I → Asset P A}

lemma stock_sum (h : ∀ i ∈ s, Stock (f i)) : Stock (∑ i ∈ s, f i) := by
  constructor
  · exact Finset.sum_nonneg fun i hi => (h i hi).pos
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => (h i hi).clone

lemma Stock.gather (hx : Stock x) (h : ∀ i ∈ s, f i ≤ x) : ∑ i ∈ s, f i ≤ x := by
  induction s using Finset.induction_on with
  | empty => simpa using hx.pos
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact hx.combine h.1 (ih h.2)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Post -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Unscored assets -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A B C : Type} [Field K] {P : Market S K}
variable [CommSemiring A] [Algebra K A] [CommSemiring B] [Algebra K B]
variable [CommSemiring C] [Algebra K C]

variable {X Y : Type} {L : Layout S X} {M : Layout S Y} {f : X → A} {g : Y → A}

/-- Post an asset on a layout, no scores. -/
def post (P : Market S K) (L : Layout S X) (f : X → A) : Asset P A :=
  mint P (baseDev L f)

lemma charge_post [Finite X] (T : A →ₗ[K] K) (L : Layout S X) (f) :
    charge T (post P L f) = embedBot (P.q.val L (fun x => T (f x))) := by
  rw [post, charge_mint]
  exact P.base ..

lemma post_eq (e : X ≃ Y) (he : L.Local M e) (hf : ∀ x, f x = g (e x)) :
    post P L f = post P M g :=
  mint_eq e he hf fun _ => rfl

@[simp] lemma issue_post (h : A →ₐ[K] B) (L : Layout S X) (f) :
    issue h (post P L f) = post P L (fun x => h (f x)) :=
  issue_mint ..

lemma post_zero : post P (Layout.subsingle S Unit) (fun _ => (1:A)) = 0 := rfl

lemma post_add (L : Layout S X) (M : Layout S Y) (f : X → A) (g) :
    post P L f + post P M g = post P (L.prod M) (fun p => f p.1 * g p.2) := by
  unfold post
  rw [← mint_prod]
  exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => zero_add _)


lemma post_sum {I : Type} [Fintype I] {X : I → Type}
    (L : ∀ i, Layout S (X i)) (f : ∀ i, X i → A) :
    ∑ i, post P (L i) (f i) = post P (Layout.pi L) (fun x => ∏ i, f i (x i)) := by
  unfold post
  rw [← mint_pi]
  exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (by simp)

lemma post_eq_coin [Finite X] (f : X → K) {c : ℝ} (hc : P.q.val L f = c) :
    post P L (fun x => algebraMap K A (f x)) = coin c :=
  scalar_eq A (D := baseDev L f) (by rw [P.base, hc]; rfl)

lemma post_le_coin [Finite X] (f : X → K) {c : ℝ} (hc : P.q.val L f ≤ c) :
    post P L (fun x => algebraMap K A (f x)) ≤ coin c :=
  scalar_le A (D := baseDev L f) (by
    rw [P.base]
    exact embedBot_le.mpr hc)

lemma post_kernel [Fintype X] [Fintype Y] (G : X × Y → K)
    (hp : (L.prod M).Pure G) (hc : ∀ x, ColumnBound P.v P.na 1 (fun y => G (x,y)))
    (hg : ∀ y, g y = ∑ x, G (x,y) • f x) :
    post P M g ≤ post P L f :=
  asset_le fun R => by
    rw [post, post, run_mint, run_mint]
    exact P.kernel G hp hc hg R


lemma post_forward [Fintype X] [Finite Y] (G : X × Y → K)
    (hp : (L.prod M).Pure G) (hc : ∀ p, P.v (G p) ≤ 1)
    (hu : ∀ x y z, G (x,y) ≠ 0 → G (x,z) ≠ 0 → y = z)
    (hg : ∀ y, g y = ∑ x, G (x,y) • f x) :
    post P M g ≤ post P L f := by
  let := Fintype.ofFinite Y
  exact post_kernel G hp
    (fun x => ColumnBound.of_single zero_le_one (fun _ => hc _) (hu x)) hg

lemma post_pull [Finite X] [Finite Y] (h : Y → X)
    (hl : M.Local L h) (hi : Function.Injective h) (hg : ∀ y, g y = f (h y)) :
    post P M g ≤ post P L f := by
  let := Fintype.ofFinite X
  refine post_forward _ (Layout.pure_eq (L.local_fst M) (hl.comp (L.local_snd M))) ?_ ?_ ?_
  · intro p; split <;> simp
  · simp only [ne_eq,ite_eq_right_iff,one_ne_zero]
    intro x y z hy hz
    exact hi (by grind)
  · simpa [ite_smul]

lemma post_push [Fintype X] [Finite Y] [DecidableEq Y] (h : X → Y)
    (hl : L.Local M h) (hg : ∀ y, g y = ∑ x, if h x = y then f x else 0) :
    post P M g ≤ post P L f := by
  refine post_forward _ (Layout.pure_eq (hl.comp (L.local_fst M)) (L.local_snd M)) ?_ ?_ ?_
  · intro p; split <;> simp
  · simp
  · simpa [ite_smul]
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Ledger -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Label portfolios -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K α β γ : Type} [Field K] {P : Market S K}

/-- An asset whose signals are functions of a label. -/
abbrev Ledger (P : Market S K) (α : Type) := Asset P (α → K)

def along (f : β → α) : (α → K) →ₐ[K] (β → K) :=
  AlgHom.pi fun b => Pi.evalAlgHom _ _ (f b)

/-- Pullback along label map. -/
def pre (f : β → α) : Ledger P α →+o Ledger P β :=
  issue (along f)

@[simp] lemma pre_mint (f : β → α) (D) :
    pre f (mint P D) = mint P (D.map (fun g => g ∘ f)) :=
  issue_mint ..

@[simp] lemma pre_post (f : β → α) {X} (L : Layout S X) (g) :
    pre f (post P L g) = post P L (fun x b => g x (f b)) :=
  issue_post ..

@[simp] lemma pre_coin (f : β → α) (c) :
    pre (P := P) f (coin c) = coin c := issue_coin ..

@[simp] lemma pre_id (x : Ledger P α) : pre id x = x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [pre_mint]
  rfl

lemma pre_le_pre (f : β → α) {x y : Ledger P α} (h : x ≤ y) :
    pre f x ≤ pre f y := (pre f).monotone' h

lemma pre_pre (f : β → α) (g : γ → β) (x : Ledger P α) :
    pre g (pre f x) = pre (f ∘ g) x := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  simp only [pre_mint]; rfl


def combine {X Y I : Type*} [Fintype I] [AddZeroClass X] [Preorder X]
    [AddCommMonoid Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    (f : I → X →+o Y) : X →+o Y where
  toFun x := ∑ i, f i x
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]
  monotone' := fun _ _ h => Finset.sum_le_sum fun i _ => (f i).monotone' h

/-- Replicate at independent labels. -/
def repeatBy (I : Type) [Fintype I] : Ledger P α →+o Ledger P (I → α) :=
  combine fun i => pre (· i)

lemma repeatBy_apply (I : Type) [Fintype I] (x : Ledger P α) :
    repeatBy I x = ∑ i, pre (· i) x := rfl

lemma repeatBy_mint (I : Type) [Fintype I] (D : Device S (α → K)) :
    repeatBy I (mint P D) =
      mint P (Device.pi (fun i => D.map fun f x => f (x i))) := by
  simp [repeatBy_apply,Function.comp_def]

def readAll (α : Type) [Finite α] : (α → K) →ₗ[K] K where
  toFun f := ∑ᶠ a, f a
  map_add' f g := by let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
  map_smul' c f := by let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.mul_sum]

lemma readAll_sum [Fintype α] (f : α → K) : readAll α f = ∑ a, f a :=
  finsum_eq_sum_of_fintype _

/-- Cost: sum label coefficients to form the tensor. -/
def cost [Finite α] : Ledger P α →o EReal :=
  charge (readAll α)


lemma cost_mint [Finite α] (D : Device S (α → K)) :
    cost (mint P D) = P.worth (D.map (readAll α)) :=
  charge_mint ..

lemma cost_mint' [Fintype α] (D : Device S (α → K)) :
    cost (mint P D) = P.worth (D.map fun f => ∑ a, f a) := by
  rw [cost_mint,show ⇑(readAll (K:=K) α) = _ from funext readAll_sum]

lemma cost_post [Fintype α] {X} [Finite X] (L : Layout S X) (f : X → α → K) :
    cost (post P L f) = embedBot (P.q.val L (fun x => ∑ a, f x a)) := by
  rw [post,cost_mint']
  exact P.base ..

lemma cost_ext [Finite α] {x y : Ledger P α}
    (h : ∀ r, cost (r + x) ≤ cost (r + y)) : x ≤ y := by
  let := Fintype.ofFinite α
  refine asset_le fun R => ?_
  let D : Device S (α → K) := R.map fun l a => l (Pi.single a 1)
  have e (z : Ledger P α) : cost (mint P D + z) = run R z := by
    obtain ⟨E,rfl⟩ := mint_surj P z
    rw [← mint_prod,cost_mint',run_mint]
    refine P.iso (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
    intro p
    change ∑ a, R.val _ (Pi.single a 1) * E.val _ a = R.val p.1 (E.val p.2)
    have hx : ∑ a, E.val p.2 a • (Pi.single a 1 : α → K) = E.val p.2 := by
      ext
      simp [Finset.sum_apply,Pi.single_apply]
    symm
    nth_rw 1 [← hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]
  rw [← e,← e]
  exact h _


variable [Finite α] [Finite β]

lemma cost_mono {x y : Ledger P α} (h : x ≤ y) : cost x ≤ cost y := cost.monotone h

@[simp] lemma cost_coin (x : Ledger P α) (c) : cost (x + coin c) = cost x + c := charge_coin ..

@[simp] lemma cost_equiv (x : Ledger P α) (e : β ≃ α) :
    cost (pre e x) = cost x := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [pre_mint,cost_mint',cost_mint']
  exact P.iso (.refl _) (fun _ _ _ h => h) (fun i => e.sum_comp (D.val i)) (fun _ => rfl)


lemma cost_prod (x : Ledger P α) (y : Ledger P β) :
    cost (pre Prod.fst x + pre Prod.snd y) = cost x + cost y := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  obtain ⟨D,rfl⟩ := mint_surj P x
  obtain ⟨E,rfl⟩ := mint_surj P y
  rw [pre_mint,pre_mint,← mint_prod,cost_mint',cost_mint',cost_mint',← P.prod]
  exact P.iso (.refl _) (fun _ _ _ h => h)
    (by simp [Fintype.sum_prod_type, Finset.sum_mul_sum]) (fun _ => rfl)


lemma Market.worth_pure (P : Market S K) : P.worth (Device.pure 1) = 0 := by
  change P.worth (baseDev _ _) = _
  rw [P.base,P.q.val_one,map_zero]

private def sell (P : Market S K) : Asset P K →+ EReal where
  toFun := charge LinearMap.id
  map_zero' := by rw [← mint_zero,charge_mint]; exact P.worth_pure
  map_add' x y := by
    obtain ⟨D,rfl⟩ := mint_surj P x
    obtain ⟨E,rfl⟩ := mint_surj P y
    rw [← mint_prod,charge_mint,charge_mint,charge_mint]
    exact P.prod D E

lemma Market.worth_pi (P : Market S K) {I : Type} [Fintype I] (D : I → Device S K) :
    P.worth (Device.pi D) = ∑ i, P.worth (D i) := by
  have e X : P.worth X = sell P (mint P X) := (charge_mint (P:=P) LinearMap.id X).symm
  simp [e]

lemma cost_repeatBy (I : Type) [Fintype I] (x : Ledger P α) :
    cost (repeatBy I x) = Fintype.card I • cost x := by
  let := Fintype.ofFinite α
  obtain ⟨D,rfl⟩ := mint_surj P x
  rw [repeatBy_mint,cost_mint',cost_mint',← Finset.card_univ,← Finset.sum_const,← P.worth_pi]
  exact P.iso (.refl _) (fun _ _ _ h => h)
    (by simp [Finset.prod_apply,Fintype.prod_sum]) (fun _ => rfl)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Stamp -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Reading assets -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K α β γ : Type} [Field K] {P : Market S K}
variable {X Y : Type}

/-- Basis vectors on a layout. -/
def labels (P : Market S K) (L : Layout S X) (f : α → X) : Ledger P α :=
  post P L (fun x a => if f a = x then 1 else 0)

@[simp] lemma pre_labels (h : β → α) (L : Layout S X) (f) :
    pre h (labels P L f) = labels P L (f ∘ h) :=
  pre_post ..

lemma labels_add (L : Layout S X) (f : α → X) (M : Layout S Y) (g : α → Y) :
    labels P L f + labels P M g = labels P (L.prod M) (fun a => (f a, g a)) := by
  unfold labels
  rw [post_add]
  congr 1
  ext ⟨x,y⟩ a
  by_cases h : f a = x <;> simp [h]

lemma labels_sum {I : Type} [Fintype I] {X : I → Type}
    (L : ∀ i, Layout S (X i)) (f : ∀ i, α → X i) :
    ∑ i, labels P (L i) (f i) = labels P (Layout.pi L) (fun a i => f i a) := by
  unfold labels
  rw [post_sum]
  congr 1
  ext x a
  rw [Finset.prod_apply]
  split
  · subst x
    simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma labels_zero : labels P (.subsingle S Unit) (fun _ : α => ()) = 0 := by
  simp [labels]
  exact post_zero


variable [Nonempty α]

lemma labels_le [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : α → X} {g : α → Y}
    (h : ∀ s a b, L.rel s (f a) (f b) → M.rel s (g a) (g b)) :
    labels P M g ≤ labels P L f := by
  let := Fintype.ofFinite X
  have : Nonempty Y := ⟨g (Classical.arbitrary _)⟩
  obtain ⟨k,hk,hfg⟩ := QPrice.local_extend (fun _ => True) f g fun _ _ _ _ _ => h _ _ _
  apply post_push k hk
  intro y
  ext a
  rw [Finset.sum_apply, Finset.sum_eq_single (f a)]
  · rw [hfg _ trivial]; simp [apply_ite (fun t : α → K => t a)]
  · intro x _ h
    split
    · exact ite_eq_right (Ne.symm h)
    · rfl
  · simp

lemma labels_eq [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : α → X} {g : α → Y}
    (h : ∀ s a b, L.rel s (f a) (f b) ↔ M.rel s (g a) (g b)) :
    labels P L f = labels P M g :=
  le_antisymm (labels_le fun _ _ _ => (h ..).mpr) (labels_le fun _ _ _ => (h ..).mp)

lemma stock_labels [Finite X] (L : Layout S X) (f : α → X) :
    Stock (labels P L f) where
  pos := by rw [← labels_zero]; exact labels_le (fun _ _ _ _ => trivial)
  clone := by rw [labels_add]; exact labels_le fun _ _ _ h => ⟨h,h⟩


variable [Finite α]

lemma cost_labels_nonneg [Finite X] (L : Layout S X) {f : α → X}
    (hf : Function.Injective f) : 0 ≤ cost (labels P L f) := by
  let := Fintype.ofFinite α
  rw [labels,cost_post]
  apply (embedBot_le (x:=0)).mpr
  obtain ⟨a⟩ : Nonempty α := inferInstance
  refine le_trans ?_ (P.q.entry_le_val L _ (f a))
  simp [hf.eq_iff]

lemma cost_labels_uniform [Finite X] {s : Finset S} (hs : s.Nonempty)
    {L : Layout S X} {f : α → X}
    (h : ∀ i a b, L.rel i (f a) (f b) ↔ (i ∈ s → a = b)) :
    cost (labels P L f) = ↑(P.q.width s * Real.log (Nat.card α)) := by
  let := Fintype.ofFinite α
  rw [labels,cost_post,Nat.card_eq_fintype_card]
  simpa only [show OAI.NumberTheory.ExtendedRiemannHypothesis.View.push f (fun _ => (1:K)) =
      fun x => ∑ a, if f a = x then 1 else 0 from funext fun x => OAI.NumberTheory.ExtendedRiemannHypothesis.View.push_apply ..,
    embedBot_coe] using congrArg embedBot (P.q.val_uniform hs f h)

/-- Stamp: print a label reading. -/
def stamp (P : Market S K) (s : S) (f : α → X) : Ledger P α :=
  labels P (.atom s _) (Set.rangeFactorization f)

lemma stock_stamp (s : S) (f : α → X) : Stock (stamp P s f) := stock_labels ..

lemma stamp_eq [Finite X] (s : S) (f : α → X) :
    stamp P s f = labels P (.atom s X) f := by
  exact labels_eq (by simp [Subtype.ext_iff])


lemma stamp_mono (s : S) {f : α → X} {g : α → Y}
    (h : ∀ a b, g a = g b → f a = f b) :
    stamp P s f ≤ stamp P s g :=
  labels_le fun _ a b hab e => Subtype.ext (h a b (congrArg Subtype.val (hab e)))

lemma stamp_congr (s : S) {f : α → X} {g : α → Y}
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    stamp P s f = stamp P s g :=
  le_antisymm (stamp_mono _ fun _ _ => (h ..).mpr) (stamp_mono _ fun _ _ => (h ..).mp)

omit [Nonempty α] in
@[simp] lemma pre_stamp [Finite β] [Nonempty β] (h : β → α) (s : S) (f : α → X) :
    pre h (stamp P s f) = stamp P s (f ∘ h) := by
  rw [stamp,pre_labels]
  exact labels_eq (by simp [Subtype.ext_iff])

lemma stamp_sum {I : Type} [Fintype I] {X : I → Type} (s : S) (f : ∀ i, α → X i) :
    ∑ i, stamp P s (f i) = stamp P s (fun a i => f i a) := by
  unfold stamp
  rw [labels_sum]
  apply labels_eq
  intro t _ _
  by_cases h : t = s <;> simp [h,Subtype.ext_iff,funext_iff]

lemma repeatBy_stamp (I : Type) [Fintype I] (s : S) (f : α → X) :
    repeatBy I (stamp P s f) = stamp P s (fun a i => f (a i)) := by
  simp [repeatBy_apply,stamp_sum,Function.comp_def]


lemma cost_stamps {I : Type} [Fintype I] [Nonempty I] (f : I → S) :
    cost (∑ i, stamp P (f i) (@id α)) =
      ↑(P.q.width (Finset.univ.image f) * Real.log (Nat.card α)) := by
  simp_rw [stamp_eq]
  rw [labels_sum]
  exact cost_labels_uniform (Finset.univ_nonempty.image _) (by simp [eq_comm])

lemma cost_stamp (s : S) :
    cost (stamp P s (@id α)) = ↑(P.q.width {s} * Real.log (Nat.card α)) := by
  simpa using cost_stamps (α:=α) (P:=P) (fun _ : Unit => s)

lemma stamp_copy (s t : S) (f : α → X) :
    stamp P s f + stamp P t f ≤
      stamp P s f + coin (P.q.dist s t * Real.log (Nat.card (Set.range f))) := by
  rw [← post_eq_coin _ (P.q.val_wire s t (Set.range f)), stamp, stamp, labels_add,
    labels,labels, post_add]
  refine post_pull (fun p => (p.1,p.1,p.2))
    (fun _ _ _ h => ⟨h.1,h⟩)
    (fun _ _ h => congrArg Prod.snd h) ?_
  rintro ⟨x,y⟩
  ext a
  by_cases e : Set.rangeFactorization f a = x
  · by_cases h : x = y <;> simp [wire,e,h]
  · simp [e]

lemma stamp_move (s t : S) (f : α → X) :
    stamp P t f ≤ stamp P s f + coin (P.q.dist s t * Real.log (Nat.card (Set.range f))) :=
  (le_add_of_nonneg_left (stock_stamp (P := P) s f).pos).trans (stamp_copy (P := P) s t f)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Sector -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Market based on sector pricing -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

def sectorMarket : Market S K where
  v := v
  na := true
  k := 1
  q := QPrice.ofUnitPrice p
  worth := Device.price p
  prod := Device.price_prod p
  bonus := Device.price_bonus p
  iso := Device.price_eq p
  base L f := by
    simpa using! p.sector_const_eq L 0 f
  kernel := by
    intro A X Y _ _ _ _ L M f g G hp hc he R
    unfold Device.price
    refine p.sector_le_of_pull_contract L
      (fun a => (a.1.1,a.2)) (fun a => G (a.2,a.1.2)) (read R (baseDev L f)).isScore
      (fun _ _ _ h => ⟨h.1.1,h.2⟩) (hp.pull (fun _ _ _ h => ⟨h.2,h.1.2⟩)) ?_ ?_
    · simp [he,mul_comm]
    · rintro ⟨⟨r,y⟩,x⟩ _ _
      exact add_le_of_nonpos_right (Real.log_nonpos (v.nonneg _) (hc x y))

lemma sector_width {s : Finset S} (hs : s.Nonempty) :
    (sectorMarket p).q.width s = W s :=
  QPrice.ofPrice_width (v := v) p zero_le_one (by simp) hs


variable {p}

lemma via [AddCommMonoid A] [Module K A] {D E : Device S A}
    (h : Device.Le p D E) :
    mint (sectorMarket p) D ≤ mint (sectorMarket p) E :=
  asset_le fun R => by rw [run_mint,run_mint]; exact h.test R

lemma same [AddCommMonoid A] [Module K A] {D E : Device S A}
    (h : Device.Same p D E) :
    mint (sectorMarket p) D = mint (sectorMarket p) E :=
  le_antisymm (via h.le) (via h.ge)

section
variable [CommSemiring A] [Algebra K A]

lemma via_fee {D E : Device S A} {c : ℝ}
    (h : ∀ R, bill p R D ≤ bill p R E + c) :
    mint (sectorMarket p) D ≤ mint (sectorMarket p) E + coin c :=
  asset_le fun R => by rw [run_coin,run_mint,run_mint]; exact h R

lemma via_stock {D : Device S A} (h : Device.Stock p D) :
    Stock (mint (sectorMarket p) D) where
  pos := via h.base
  clone := by rw [← mint_prod]; exact via h.clone

end

variable (p)
variable [CommRing A] [Algebra K A]
open Chip

/-- Tap on signal. -/
def port (u : Pair S) (z : A) := mint (sectorMarket p) (tap u.site u.score z)

lemma stock_port (u : Pair S) (z : A) : Stock (port p u z) :=
  via_stock (stock_tap ..)

lemma port_fit {u v' : Pair S} (h : u.Fits v') (z : A) :
    port p u z ≤ port p v' z := by
  unfold port
  rw [h.1]
  exact via (tap_weaken p _ h.2 _)

@[simp] lemma port_neg (u : Pair S) (z : A) : port p u (-z) = port p u z :=
  same (tap_neg ..)

lemma issue_port {B : Type} [CommRing B] [Algebra K B]
    (g : A →ₐ[K] B) (u : Pair S) (z : A) :
    issue g (port p u z) = port p u (g z) := by
  unfold port
  rw [issue_mint]
  exact same (tap_map ..)

/-- Ports bundle. -/
def bank (F : Finset (Pair S)) (z : A) :=
  mint (sectorMarket p) (bundle F z)

lemma bank_sum (F : Finset (Pair S)) (z : A) :
    bank p F z = ∑ u : F, port p u z :=
  mint_pi ..

lemma stock_bank (F : Finset (Pair S)) (z : A) : Stock (bank p F z) :=
  via_stock (stock_bundle ..)

@[simp] lemma bank_empty (z : A) : bank p ∅ z = 0 :=
  same (bundle_empty ..)

@[simp] lemma bank_singleton (u : Pair S) (z : A) : bank p {u} z = port p u z :=
  same (bundle_singleton ..)


variable {p} {F G : Finset (Pair S)} {u : Pair S} {z : A}

lemma port_le_bank (h : u ∈ F) : port p u z ≤ bank p F z :=
  via (tap_le_bundle h)

lemma Stock.bank_le {x : Asset (sectorMarket p) A}
    (hs : Stock x) (h : ∀ u ∈ F, port p u z ≤ x) :
    bank p F z ≤ x := by
  rw [bank_sum]
  exact hs.gather (fun u _ => h u u.property)

lemma bank_increment {a b : ℝ}
    (ha : model p u F = a) (hb : model p u (F ∪ G) = b) (z : A) :
    bank p G z ≤ bank p (insert u F) z + coin (b - a) := by
  refine via_fee (fun R => ?_)
  rw [EReal.coe_sub, sub_eq_add_neg, ← add_assoc, ← EReal.coe_neg]
  have h := universal p u F G R z
  rw [ha,hb] at h
  simpa only [add_assoc, ← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero] using add_le_add_left h ((-a : ℝ) : EReal)

lemma stamp_port [Finite α] {u : Pair S} {z : α → K}
    (hb : ∀ a, z a ≠ 0 → u.score + Real.log (v (z a)) ≤ 0) :
    port p u z ≤ stamp (sectorMarket p) u.site z := by
  let := Fintype.ofFinite (Set.range z)
  refine via (here_le_sum (here_tap ..) ?_ (Y:=Set.range z) (fun _ a => a)
    (fun n a => a.val^n) (fun _ => Finset.univ) ?_ ?_)

  · exact ⟨fun _ _ _ => .rfl⟩
  · intro n; ext; simp [Finset.sum_apply]
  · rintro (_|n) ⟨_,a,rfl⟩ _ hn
    · simp
    rw [map_pow,Real.log_pow,mul_comm]
    change _ * _ + _ ≤ 0
    rw [← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hb a (fun e => hn (by simp [e]))) (Nat.cast_nonneg (n+1))
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Laurent -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Chipped signals as Laurent polynomials -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Spool
open Chip AddMonoidAlgebra

variable {R L α β : Type} [Field L]

abbrev Wires (R L α : Type) [Field L] := α → AddMonoidAlgebra L (R → ℤ)

/-- Y_r (the row variable will be −Y_r). -/
def y (r : R) : Wires R L α := fun _ => single (Pi.single r 1) 1

/-- Inverse variable. -/
def inv (r : R) : Wires R L α := fun _ => single (-Pi.single r 1) 1

def feed : (α → L) →ₐ[L] Wires R L α :=
  AlgHom.pi (fun a => (Algebra.ofId L _).comp (Pi.evalAlgHom _ _ a))

lemma feed_apply (z : α → L) (a : α) : feed (R:=R) z a = single 0 (z a) := rfl

def route : Signal R L α →+* Wires R L α :=
  MvPolynomial.eval₂Hom feed.toRingHom fun r => -y r

@[simp] lemma route_ofFun (z : α → L) :
    route (R:=R) (ofFun z) = feed z := by simp [route,ofFun]

@[simp] lemma route_variableAt (r : R) :
    route (variableAt r : Signal R L α) = -y r := by simp [route,variableAt]

def link (f : β → α) : Wires R L α →ₐ[L] Wires R L β :=
  AlgHom.pi fun b => Pi.evalAlgHom _ _ (f b)

@[simp] lemma link_y (f : β → α) (r : R) : link (L:=L) f (y r) = y r := rfl
@[simp] lemma link_inv (f : β → α) (r : R) : link (L:=L) f (inv r) = inv r := rfl

lemma route_pull (f : β → α) (z : Signal R L α) :
    route (signalPull f z) = link f (route z) := by
  induction z using MvPolynomial.induction_on with
  | C a => simp [route,signalPull]; rfl
  | add _ _ h i => simp [h,i]
  | mul_X _ r h =>
    simp only [map_mul,h]
    simp [route,signalPull]

/-- Uses only these row variables. -/
def Uses (s : Set R) (x : Wires R L α) :=
  ∀ r ∉ s, ∀ a m, m r ≠ 0 → (x a).coeff m = 0

variable {s t : Set R} {x z : Wires R L α}

lemma uses_feed (s : Set R) (x : α → L) : Uses s (feed x) := by
  intro r _ a m h
  simp [feed_apply,show (0 : R → ℤ) ≠ m from fun e => h (by rw [← e]; rfl)]

lemma uses_one (s : Set R) : Uses s (1 : Wires R L α) := by
  simpa using uses_feed s (1 : α → L)

lemma uses_y {r} (h : r ∈ s) : Uses s (y r : Wires R L α) := by
  intro p hp a m hm
  have : (Pi.single r 1 : R → ℤ) ≠ m := fun e => hm (by rw [← e]; exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem h hp).symm _)
  simp [y,this]

lemma uses_inv {r} (h : r ∈ s) : Uses s (inv r : Wires R L α) := by
  intro p hp a m hm
  have : (-Pi.single r 1 : R → ℤ) ≠ m := fun e => hm (by rw [← e]; simp [(ne_of_mem_of_not_mem h hp).symm])
  simp [inv,this]

lemma Uses.neg (h : Uses s x) : Uses s (-x) := by
  intro r hr a m hm
  simp [h r hr a m hm]

lemma Uses.add (h : Uses s x) (g : Uses s z) : Uses s (x+z) := by
  intro r hr a m hm
  simp [h r hr a m hm,g r hr a m hm]

lemma Uses.mul (h : Uses s x) (g : Uses s z) : Uses s (x*z) := by
  intro r hr a m hm
  rw [Pi.mul_apply,coeff_mul_apply_left]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd0 : d r = 0 := not_not.mp fun e => Finsupp.mem_support_iff.mp hd (h r hr a d e)
  dsimp only
  rw [g r hr a _ (by simpa [hd0] using hm),mul_zero]

lemma Uses.pow (h : Uses s x) (n : ℕ) : Uses s (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact uses_one _
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma uses_route {p : Signal R L α} (h : vars p ⊆ s) : Uses s (route p) := by
  let e : R → Wires R L α := fun r => if r ∈ s then -y r else 1
  unfold route
  rw [MvPolynomial.eval₂Hom_congr' (g₂:=e) rfl (fun r hr _ => by simp [e,h hr]) rfl]
  clear h
  induction p using MvPolynomial.induction_on with
  | C a => simpa using uses_feed s a
  | add _ _ h i => rw [map_add]; exact h.add i
  | mul_X _ r h =>
    rw [map_mul,MvPolynomial.eval₂Hom_X']
    refine h.mul ?_
    unfold e
    split
    · exact (uses_y ‹_›).neg
    · exact uses_one _

/-- Evaluation: total constant coefficient. -/
def echo [Finite α] : Wires R L α →ₗ[L] L where
  toFun x := ∑ᶠ a, (x a).coeff 0
  map_add' x z := by let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.sum_add_distrib]
  map_smul' c x := by let := Fintype.ofFinite α; simp [finsum_eq_sum_of_fintype,Finset.mul_sum]

lemma echo_sum [Fintype α] (x : Wires R L α) :
    echo x = ∑ a, (x a).coeff 0 := finsum_eq_sum_of_fintype _

variable [Finite α] [Finite β]

lemma echo_feed (x : α → L) :
    echo (R:=R) (feed x) = readAll α x := by
  let := Fintype.ofFinite α
  simp [echo_sum,feed_apply,readAll_sum]

lemma echo_link (f : β ≃ α) (x : Wires R L α) :
    echo (link f x) = echo x := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [echo_sum,echo_sum]
  exact f.sum_comp fun a => (x a).coeff 0

lemma echo_prod {w : Wires R L β}
    (h : Uses s x) (g : Uses t w) (d : Disjoint s t) :
    echo (link Prod.fst x * link Prod.snd w) = echo x * echo w := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [echo_sum,echo_sum,echo_sum,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change (x a * w b).coeff 0 = _
  rw [coeff_mul_apply_left,Finsupp.sum,Finset.sum_eq_single 0]
  · simp
  · intro m hm hn
    obtain ⟨r,hr⟩ : ∃ r, m r ≠ 0 := Function.ne_iff.mp hn
    have hs : r ∈ s := not_not.mp fun h' => Finsupp.mem_support_iff.mp hm (h r h' a m hr)
    rw [g r (Set.disjoint_left.mp d hs) b _ (by simpa using hr),mul_zero]
  · simp; exact Or.inl

open Polynomial

variable {r : R}

lemma echo_letter (h : Uses s x) (hr : r ∉ s) (i e : ℕ) :
    echo (x * (y r^i * inv r^e)) = echo (x * ((Polynomial.X^i).coeff e)) := by
  let := Fintype.ofFinite α
  rw [echo_sum,echo_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold y inv
  rw [Pi.mul_apply,Pi.mul_apply,Pi.pow_apply,Pi.pow_apply,single_pow,single_pow,single_mul_single,
    coeff_mul_single_apply,coeff_X_pow]
  split
  · subst e; simp
  · rw [h r hr a _ (by simp; omega)]
    simp

lemma echo_fresh (h : Uses s x) (g : Uses s z) (hr : r ∉ s) (i j e : ℕ) :
    echo (x * (y r^i * (z+y r)^j * inv r^e)) =
      echo (x * ((Polynomial.X^i * (C z + Polynomial.X)^j).coeff e)) := by
  induction j generalizing i x with
  | zero => simpa only [pow_zero,mul_one] using echo_letter h hr i e
  | succ j ih =>
    rw [pow_succ, pow_succ,
      show x * (y r^i * ((z+y r)^j * (z+y r)) * inv r^e) =
        x*z * (y r^i * (z+y r)^j * inv r^e) + x * (y r^(i+1) * (z+y r)^j * inv r^e) by ring,
      map_add,ih (h.mul g),ih h,
      show Polynomial.X^i * ((C z + Polynomial.X)^j * (C z + Polynomial.X)) =
        C z * (Polynomial.X^i * (C z + Polynomial.X)^j) +
        Polynomial.X^(i+1) * (C z + Polynomial.X)^j by ring,
      Polynomial.coeff_add, coeff_C_mul,mul_add,map_add,mul_assoc]
end Spool
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Convoy -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Transport coupons -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open WireGeometry
variable {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  {U : Finset T → ℝ}


/-- A price extension and a fraction. -/
structure Window (p : Price W v) (t : ℝ) (T : Type) where
  U : Finset T → ℝ
  q : Price U v
  inc : S → T
  extends_price : q.Extends inc p
  frac : t ∈ Set.Icc 0 1

variable {p : Price W v} {t : ℝ} (w : Window p t T)

structure Lane where
  left : S
  right : S
  mid : T
  fits : Between w.q.d (w.inc left) (w.inc right) mid t

variable {A B : Type}

/-- A device with three scores. -/
structure Truck (A : Type) where
  X : Type
  lay : Layout (Lane w) X
  few : lay.supp.Finite
  val : X → A
  l : X → ℝ
  r : X → ℝ
  m : X → ℝ
  ls : lay.IsScore l
  rs : lay.IsScore r
  ms : lay.IsScore m
  bound (x) : m x ≤ (1-t)*l x + t*r x

variable {w}

abbrev send (f : S → T) (d : Device S A) : Device T A :=
  ⟨d.X,d.loc.map f,d.w,d.isScore.map _,d.val⟩

abbrev Truck.L (d : Truck w A) : Device S A :=
  ⟨d.X,d.lay.map Lane.left,d.l,d.ls.map _,d.val⟩

abbrev Truck.R (d : Truck w A) : Device S A :=
  ⟨d.X,d.lay.map Lane.right,d.r,d.rs.map _,d.val⟩

abbrev Truck.M (d : Truck w A) : Device T A :=
  ⟨d.X,d.lay.map Lane.mid,d.m,d.ms.map _,d.val⟩


abbrev Truck.prod [Mul A] (d e : Truck w A) : Truck w A where
  X := d.X × e.X
  lay := d.lay.prod e.lay
  few := (d.few.union e.few).subset (Layout.supp_prod ..)
  val p := d.val p.1 * e.val p.2
  l p := d.l p.1 + e.l p.2
  r p := d.r p.1 + e.r p.2
  m p := d.m p.1 + e.m p.2
  ls := d.ls.prod e.ls
  rs := d.rs.prod e.rs
  ms := d.ms.prod e.ms
  bound x := by
    rw [mul_add,mul_add,add_add_add_comm]
    exact add_le_add (d.bound _) (e.bound _)

variable [CommRing A] [Algebra K A]

/-- Assets coupled for a convexity estimate by a truck; middle owed via
the extension. -/
def Convoy (w : Window p t T) (x y z : Asset (sectorMarket p) A) (fee : ℝ) : Prop :=
  ∃ (d : Truck w A) (b : Device S A), b.loc.supp.Finite ∧
    x = mint _ d.L ∧ y = mint _ d.R ∧ z = mint _ b ∧
    mint (sectorMarket w.q) (send w.inc b) ≤ mint _ d.M + coin fee

variable {x y z : Asset (sectorMarket p) A} {c : ℝ}

lemma Convoy.issue [CommRing B] [Algebra K B] (h : Convoy w x y z c) (f : A →ₐ[K] B) :
    Convoy w (issue f x) (issue f y) (issue f z) c := by
  obtain ⟨d,b,g,rfl,rfl,rfl,h⟩ := h
  refine ⟨{d with val := f ∘ d.val}, b.map f,g,
    issue_mint ..,issue_mint ..,issue_mint ..,?_⟩
  simpa using! (Aero.issue f).monotone' h


omit [CommRing A] [Algebra K A] in
lemma dev_congr {X : Type} {l l' : Layout S X} (he : l = l') {w : X → ℝ} {h h'} {f : X → A} :
    (⟨X,l,w,h,f⟩ : Device S A) = ⟨X,l',w,h',f⟩ := by cases he; rfl

lemma Convoy.add {x' y' z' : Asset (sectorMarket p) A} {c'}
    (h : Convoy w x y z c) (h' : Convoy w x' y' z' c') :
    Convoy w (x+x') (y+y') (z+z') (c+c') := by
  obtain ⟨d,b,g,rfl,rfl,rfl,h⟩ := h
  obtain ⟨e,b',g',rfl,rfl,rfl,h'⟩ := h'
  simp only [← mint_prod]
  refine ⟨d.prod e,b.prod b',(g.union g').subset (Layout.supp_prod ..),?_,?_,rfl,?_⟩
  · exact congrArg _ (dev_congr (Layout.map_prod ..).symm)
  · exact congrArg _ (dev_congr (Layout.map_prod ..).symm)
  rw [show (d.prod e).M = d.M.prod e.M from dev_congr (Layout.map_prod ..),
    show send w.inc (b.prod b') = (send w.inc b).prod (send w.inc b') from
      dev_congr (Layout.map_prod ..), mint_prod,mint_prod,map_add, add_add_add_comm (mint _ d.M)]
  exact add_le_add h h'

lemma Convoy.weaken (h : Convoy w x y z c) {e} (he : c ≤ e) : Convoy w x y z e :=
  let ⟨d,b,g,l,r,m,h⟩ := h
  ⟨d,b,g,l,r,m,h.trans (add_le_add le_rfl (coin_mono he))⟩


lemma Convoy.charge_le (h : Convoy w x y z c) (f : A →ₗ[K] K) :
    charge f z ≤ ↑(1-t)*charge f x + t*charge f y + c := by
  obtain ⟨d,b,g,rfl,rfl,rfl,h⟩ := h
  have u := (Aero.charge f).monotone h
  rw [charge_coin, charge_mint,charge_mint] at u
  rw [charge_mint,charge_mint,charge_mint]
  change w.q.sector (b.loc.map w.inc) b.w _ ≤ _ at u
  rw [Price.Extends.sector w.extends_price g b.isScore] at u
  refine u.trans (add_le_add ?_ le_rfl)
  have e (r : Lane w → S) (s) (hs : d.lay.IsScore s) :
      w.q.sector (d.lay.map (w.inc ∘ r)) s (f ∘ d.val) =
        p.sector (d.lay.map r) s (f ∘ d.val) := by
    rw [Layout.map_comp]
    exact Price.Extends.sector w.extends_price (by rw [Layout.supp_map]; exact d.few.image _) (hs.map _) _
  have hh := w.q.sector_between d.few d.ls d.rs (T:=f ∘ d.val) w.frac
    (w.inc ∘ Lane.left) (w.inc ∘ Lane.right) Lane.mid (fun i => i.fits)
    (fun x _ => d.bound x)
  rw [e _ _ d.ls,e _ _ d.rs] at hh
  exact hh


lemma Convoy.le (h : Convoy w x y z c) (f : A →ₗ[K] K)
    {a b : ℝ} (ha : charge f x ≤ a) (hb : charge f y ≤ b) :
    charge f z ≤ ↑((1-t)*a + t*b + c) := by
  apply (h.charge_le f).trans
  rw [EReal.coe_add,EReal.coe_add,EReal.coe_mul,EReal.coe_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (EReal.coe_nonneg.mpr (sub_nonneg.mpr w.frac.2)))
    (mul_le_mul_of_nonneg_left hb (EReal.coe_nonneg.mpr w.frac.1))) le_rfl


private lemma layunit {l l' : Layout S Unit} : l = l' := by
  apply Layout.ext
  rintro s ⟨⟩ ⟨⟩
  constructor <;> exact fun _ => Layout.refl ..

lemma convoy_coin (a b c : ℝ) :
    Convoy w (coin (A:=A) a) (coin b) (coin c) (c - ((1-t)*a+t*b)) := by
  let d := (1-t)*a+t*b
  let g : Truck w A :=
    ⟨Unit, .subsingle _ _, Layout.finite_supp _, fun _ => 1,
      fun _ => 0+a, fun _ => 0+b, fun _ => 0+d,
      .const _ _, .const _ _, .const _ _, by simp [d]⟩
  refine ⟨g,(Device.pure 1).bonus c, Layout.finite_supp _,
    congrArg (mint _) (dev_congr layunit),
    congrArg (mint _) (dev_congr layunit),rfl,?_⟩
  rw [show g.M = (Device.pure 1).bonus d from dev_congr layunit,
    show send w.inc ((Device.pure (1:A)).bonus c) = (Device.pure 1).bonus c from dev_congr layunit]
  change coin c ≤ coin d + coin (A:=A) (P:=sectorMarket w.q) (c-d)
  rw [← map_add,add_sub_cancel]


lemma convoy_coin_refl (a : ℝ) : Convoy w (coin (A:=A) a) (coin a) (coin a) 0 :=
  (convoy_coin a a a).weaken (le_of_eq (by ring))

lemma convoy_zero : Convoy w (0 : Asset _ A) 0 0 0 := by simpa using convoy_coin_refl (w:=w) (A:=A) 0

lemma Convoy.plus {x' y' z' : Asset (sectorMarket p) A}
    (h : Convoy w x y z 0) (h' : Convoy w x' y' z' 0) :
    Convoy w (x+x') (y+y') (z+z') 0 := by simpa using h.add h'

lemma convoy_sum {I : Type*} {s : Finset I} {f g k : I → Asset (sectorMarket p) A}
    (h : ∀ i ∈ s, Convoy w (f i) (g i) (k i) 0) :
    Convoy w (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, k i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact convoy_zero
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.plus (ih h.2)


def Window.Paths (w : Window p t T) (l r m : S) :=
  Between w.q.d (w.inc l) (w.inc r) (w.inc m) t

lemma Window.paths_refl (w : Window p t T) (s : S) : w.Paths s s s := by
  simp [Paths, Between]

open Chip

lemma convoy_port (z : A) {l r m : Pair S} (hs : w.Paths l.site r.site m.site)
    (h : m.score ≤ (1-t)*l.score + t*r.score) :
    Convoy w (port p l z) (port p r z) (port p m z) 0 := by
  let s : Lane w := ⟨_,_,_,hs⟩
  let g : Truck w A :=
    ⟨ℕ, .atom s _, (Set.finite_singleton _).subset (Layout.supp_atom ..),
      fun i => z ^ i,
      fun i => l.score*i, fun i => r.score*i, fun i => m.score*i,
      Layout.isScore_atom .., Layout.isScore_atom .., Layout.isScore_atom ..,
      fun i => by rw [← mul_assoc, ← mul_assoc, ← add_mul]
                  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)⟩
  refine ⟨g, tap m.site m.score z, (Set.finite_singleton _).subset (Layout.supp_atom ..),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
    rfl, ?_⟩
  rw [map_zero,add_zero]
  exact le_of_eq (congrArg (mint _) (dev_congr (by rw [Layout.map_atom,Layout.map_atom])))

lemma convoy_port_refl (z : A) (u : Pair S) :
    Convoy w (port p u z) (port p u z) (port p u z) 0 :=
  convoy_port z (w.paths_refl _) (le_of_eq (by ring))


lemma convoy_stamp {α B : Type} [Finite α] [Nonempty α]
    (s : Lane w) (f : α → B) (m : S) :
    Convoy w (stamp _ s.left f) (stamp _ s.right f) (stamp _ m f)
      (w.q.d s.mid (w.inc m) * Real.log (Nat.card (Set.range f))) := by
  let X := Set.range f
  let v (x : X) (a : α) : K := @ite K (Set.rangeFactorization f a = x) (Classical.propDecidable _) 1 0
  let g : Truck w (α → K) :=
    ⟨X, .atom s _, (Set.finite_singleton _).subset (Layout.supp_atom ..),
      v,fun _ => 0,fun _ => 0, fun _ => 0,.const _ _,.const _ _,.const _ _, by simp⟩
  refine ⟨g,Device.atom m (fun _ => 0) v,
    (Set.finite_singleton _).subset (Layout.supp_atom ..),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])),
    congrArg (mint _) (dev_congr (by rw [Layout.map_atom])), rfl,?_⟩
  rw [show send w.inc (Device.atom m (fun _ => 0) v) =
    Device.atom (w.inc m) (fun _ => 0) v from dev_congr (by rw [Layout.map_atom]),
    show g.M = Device.atom s.mid (fun _ => 0) v from dev_congr (by rw [Layout.map_atom])]
  have h := stamp_move (P:=sectorMarket w.q) s.mid (w.inc m) f
  rw [QPrice.dist,sector_width _ (by simp)] at h
  exact h
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Hunt -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Approximation from menus -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open scoped Pointwise

variable {S K α : Type} [Field K] {P : Market S K} {s : Finset S} {x y : Ledger P α}


/-- Device supported on these sites. -/
def Here (s : Finset S) (x : Ledger P α) : Prop :=
  ∃ D, mint P D = x ∧ D.loc.supp ⊆ s

lemma Here.add (h : Here s x) (g : Here s y) : Here s (x + y) := by
  obtain ⟨D,rfl,h⟩ := h
  obtain ⟨E,rfl,g⟩ := g
  exact ⟨_,mint_prod ..,(Layout.supp_prod ..).trans (Set.union_subset h g)⟩


lemma here_zero : Here s (0 : Ledger P α) :=
  ⟨_,mint_zero _,by simp [Layout.supp]⟩

lemma here_coin (c : ℝ) : Here s (coin c : Ledger P α) :=
  ⟨_,rfl,by simp [Layout.supp]⟩

lemma here_stamp {i} (hi : i ∈ s) {B : Type} (f : α → B) :
    Here s (stamp P i f) :=
  ⟨_,rfl,(Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hi)⟩

variable [Finite α] {c d : ℝ} {X Y : Set (Ledger P α)}


/-- Every finite payoff achievable with x can be matched with an entry from X
up to c, in any context supported on s. -/
structure Hunt (s : Finset S) (x : Ledger P α) (X : Set (Ledger P α)) (c : ℝ) : Prop where
  here : Here s x
  offer {z : Ledger P α} (hz : Here s z) {r : ℝ} (e : cost (z+x) = r) :
    ∃ y ∈ X, Here s y ∧ ∃ b : ℝ, cost (z+y) = b ∧ r ≤ b+c


lemma hunt_refl (hx : Here s x) (hm : x ∈ X) (hc : 0 ≤ c) : Hunt s x X c :=
  ⟨hx,by intro _ _ _ e; exact ⟨_,hm,hx,_,e,le_add_of_nonneg_right hc⟩⟩

lemma Hunt.add (h : Hunt s x X c) (g : Hunt s y Y d) :
    Hunt s (x+y) (X+Y) (c+d) := by
  refine ⟨h.here.add g.here,?_⟩
  intro z hz r e
  rw [← add_assoc] at e
  obtain ⟨y',hy,sy,a,ea,hra⟩ := g.offer (hz.add h.here) e
  rw [add_right_comm] at ea
  obtain ⟨x',hx,sx,b,eb,hab⟩ := h.offer (hz.add sy) ea
  exact ⟨_,Set.add_mem_add hx hy, sx.add sy,b,by rw [← add_assoc, add_right_comm, eb], by linarith⟩

lemma Hunt.mono (h : Hunt s x X c) (hd : c ≤ d) : Hunt s x X d := by
  refine ⟨h.here,?_⟩
  intro z hz r e
  obtain ⟨y,hy,sy,a,ea,hra⟩ := h.offer hz e
  exact ⟨_,hy,sy,_,ea,hra.trans (add_le_add le_rfl hd)⟩


omit [Finite α] in
abbrev replace (D : Device S (α → K)) (f : D.X → α → K) :=
  { D with val := f }

variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)
  {I : Type} [Fintype I]


lemma fragment (hs : s.Nonempty)
    (D : Device S (α → K)) (hD : D.loc.supp ⊆ s)
    (f : I → D.X → α → K) (hf : ∀ a, D.val a = ∑ i, f i a)
    {z : Ledger (sectorMarket p) α} (hz : Here s z) {r b : ℝ}
    (e : cost (z + mint _ D) = r) (h : b + W s * Real.log (Fintype.card I) < r) :
    ∃ i, b < cost (z + mint _ (replace D (f i))) := by
  by_contra! hc
  obtain ⟨Z,rfl,hZ⟩ := hz
  let A (d : Device S (α → K)) := (Z.prod d).map (readAll α)
  have eq (d) : cost (mint (sectorMarket p) Z + mint _ d) =
      p.sector (A d).loc (A d).w (A d).val := by rw [← mint_prod, cost_mint]; rfl
  have ha : (A D).val = ∑ i, (A (replace D (f i))).val := by
    ext
    simp [A,replace,hf,Finset.sum_apply,Finset.mul_sum]
  refine not_le.mpr (EReal.coe_lt_coe_iff.mpr h) ?_
  rw [← e,eq,ha]
  exact p.sector_sum_le hs ((Layout.supp_prod ..).trans (Set.union_subset hZ hD))
    (A D).isScore (fun i => (eq _).ge.trans (hc i))


lemma hunt_fragments (hs : s.Nonempty)
    (D : Device S (α → K)) (hD : D.loc.supp ⊆ s)
    (f : I → D.X → α → K) (hf : ∀ a, D.val a = ∑ i, f i a)
    (hd : W s * Real.log (Fintype.card I) < d)
    (X : Set (Ledger (sectorMarket p) α))
    (hx : ∀ i,
      (∃ y ∈ X, Here s y ∧
        mint _ (replace D (f i)) ≤ y + coin (c-d) ∧
        (∃ fee, y ≤ mint _ D + coin fee)) ∨
      mint (sectorMarket p) (replace D (f i)) ≤ mint _ D + coin (-d)) :
    Hunt s (mint _ D) X c := by
  refine ⟨⟨_,rfl,hD⟩,?_⟩
  intro z hz r e
  obtain ⟨i,hi⟩ := fragment p hs D hD f hf hz e (b:=r-d) (by linarith)
  rcases hx i with ⟨y,hy,sy,lo,fee,hfee⟩|tail
  swap
  · have t := hi.trans_le (cost_mono (add_le_add le_rfl tail))
    rw [← add_assoc, cost_coin,e, ← EReal.coe_add,← sub_eq_add_neg] at t
    exact lt_irrefl _ t |>.elim
  have upper := cost_mono (add_le_add (le_refl z) hfee)
  rw [← add_assoc,cost_coin,e,← EReal.coe_add] at upper
  have lower := hi.trans_le (cost_mono (add_le_add le_rfl lo))
  rw [← add_assoc, cost_coin] at lower

  refine ⟨_,hy,sy,?_⟩
  generalize cost (z+y) = u at *
  induction u
  · simp at lower
  swap; · exact (EReal.coe_ne_top _ (top_unique upper)).elim
  refine ⟨_,rfl,?_⟩
  rw [← EReal.coe_add,EReal.coe_lt_coe_iff] at lower
  linarith
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Spool -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Spools: assets on Laurent signals -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Spool
open Chip

variable {S R L α β : Type} [Field L] {P : Market S L}

abbrev Rack (P : Market S L) (R α : Type) := Asset P (Wires R L α)

def plant : Ledger P α →+o Rack P R α := issue feed

lemma plant_le_plant {x z : Ledger P α} (h : x ≤ z) :
    plant (R:=R) x ≤ plant z := plant.monotone' h

@[simp] lemma plant_coin (c : ℝ) : plant (P:=P) (R:=R) (α:=α) (coin c) = coin c := issue_coin ..

lemma plant_pre (f : β → α) (x : Ledger P α) :
    plant (R:=R) (pre f x) = issue (link f) (plant x) := by
  rw [plant,pre,issue_issue,plant,issue_issue]
  rfl

/-- Wound on a particular set of rows. -/
def Wound (s : Set R) (x : Rack P R α) :=
  ∃ D, x = mint P D ∧ ∀ u, Uses s (D.val u)

variable {s t : Set R} {x z : Rack P R α}

lemma Wound.add (h : Wound s x) (g : Wound s z) : Wound s (x+z) := by
  obtain ⟨D,rfl,h⟩ := h
  obtain ⟨E,rfl,g⟩ := g
  exact ⟨_,(mint_prod P D E).symm, fun u => (h u.1).mul (g u.2)⟩

lemma wound_plant (s : Set R) (x : Ledger P α) : Wound s (plant x) := by
  obtain ⟨D,rfl⟩ := mint_surj P x
  exact ⟨_,issue_mint ..,fun _ => uses_feed s _⟩

lemma wound_zero (s : Set R) : Wound s (0 : Rack P R α) := by simpa using wound_plant s (0 : Ledger P α)
lemma wound_coin (s : Set R) (c) : Wound s (coin c : Rack P R α) := by
  simpa using wound_plant s (coin c : Ledger P α)

section
variable [Finite α] [Finite β]

/-- Charge (constant-coefficient sum reader). -/
def play : Rack P R α →o EReal := charge echo

lemma play_mint (D : Device S (Wires R L α)) :
    play (mint P D) = P.worth (D.map echo) := charge_mint ..

lemma play_mono (h : x ≤ z) : play x ≤ play z := play.monotone h

@[simp] lemma play_coin (x : Rack P R α) (c) : play (x + coin c) = play x + c := charge_coin ..

lemma play_pay {c : ℝ} (h : x ≤ z + coin c) : play x ≤ play z + c := by rw [← play_coin]; exact play_mono h

lemma play_plant (x : Ledger P α) : play (plant (R:=R) x) = cost x := by
  rw [plant,play,charge_issue,cost]
  congr 2
  exact LinearMap.ext echo_feed

lemma play_link (f : β ≃ α) (x : Rack P R α) : play (issue (link f) x) = play x := by
  rw [play,charge_issue,play]
  congr 2
  exact LinearMap.ext (echo_link f)

lemma play_prod {w : Rack P R β} (h : Wound s x) (g : Wound t w) (d : Disjoint s t) :
    play (issue (link Prod.fst) x + issue (link Prod.snd) w) = play x + play w := by
  obtain ⟨D,rfl,h⟩ := h
  obtain ⟨E,rfl,g⟩ := g
  rw [issue_mint,issue_mint,← mint_prod,play_mint,play_mint,play_mint,← P.prod]
  exact P.iso (.refl _) (fun _ _ _ h => h)
    (fun u => echo_prod (h u.1) (g u.2) d) (fun _ => rfl)

end

variable {W : Finset S → ℝ} {v : AbsoluteValue L ℝ} {p : Price W v}
  {a : Wires R L α}

lemma wound_port {u : Pair S} (h : Uses s a) : Wound s (port p u a) :=
  ⟨_,rfl,h.pow⟩

lemma wound_bank {F : Finset (Pair S)} (h : Uses s a) : Wound s (bank p F a) :=
  ⟨_,rfl,fun u => by rw [bundle_val_pow]; exact h.pow _⟩

variable (p) (u : Pair S) (F G : Finset (Pair S))

/-- Row split, not yet dummy-adjusted. -/
def packet (r : R) (a : Wires R L α) : Rack (sectorMarket p) R α :=
  bank p F (y r) + bank p G (a+y r) + port p ⟨u.site,-u.score⟩ (inv r)

lemma link_packet (f : β → α) (r : R) (a : Wires R L α) :
    issue (link f) (packet p u F G r a) = packet p u F G r (link f a) := by
  simp [packet,bank_sum,issue_port]

lemma wound_packet {r : R} (h : Uses s a) (g : r ∈ s) : Wound s (packet p u F G r a) :=
  ((wound_bank (uses_y g)).add (wound_bank (h.add (uses_y g)))).add (wound_port (uses_inv g))

/-- Opening a fresh packet amounts to consuming the row and reading the mask. -/
lemma play_packet [Finite α] {x : Rack (sectorMarket p) R α} (hx : Wound s x)
    (h : Uses s a) {r : R} (hr : r ∉ s) :
    play (x + packet p u F G r a) =
      play (x + mint (sectorMarket p) (mask u F G a)) := by
  obtain ⟨D,rfl,hx⟩ := hx
  unfold packet bank port
  rw [← mint_prod, ← mint_prod, ← mint_prod, ← mint_prod, play_mint, play_mint]
  refine (sectorMarket p).iso (.refl _) (fun _ _ _ h => h) ?_ ?_
  · rintro ⟨d,⟨f,g⟩,e⟩
    change echo (D.val d *
        ((bundle F (y r)).val f * (bundle G (a+y r)).val g * inv r ^ e)) =
      echo (D.val d * (mask u F G a).val ((f,g),e))
    rw [bundle_val_pow,bundle_val_pow,mask_val]
    exact echo_fresh (hx d) h hr ..
  · simp
end Spool
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Scope -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Two-ended instrument -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Polynomial Chip
variable (lo hi : Pair S)

/-- Sensor device with plus at lower pair; requested powers at plus,
readout at minus. Convention output legs are indexed in that order. -/
abbrev scopeDev [CommRing A] (z : A) : Device S A :=
  (tap lo.site lo.score (C z + Polynomial.X)).row hi

/-- Unnormalized asset. -/
def scope [CommRing A] [Algebra K A] (z : A) :=
  mint (sectorMarket p) (scopeDev lo hi z)

def pulse := hingeCost (p.d lo.site hi.site) (hi.score - lo.score)

/-- Valid pair. -/
def Low := lo.score < hi.score ∨ lo = hi

lemma scope_val [CommRing A] (z : A) (j k : ℕ) :
    (scopeDev lo hi z).val (j,k) = j.choose k * z ^ (j-k) := by
  change ((C z + Polynomial.X)^j).coeff k = _
  rw [add_comm, coeff_X_add_C_pow,mul_comm]

variable [CommRing A] [Algebra K A]

lemma scope_mask (z : A) :
    scope p lo hi z =
      mint (sectorMarket p) (mask hi ∅ {lo} z) :=
  same ((bundle_singleton ..).symm.trans ((one_prod ..).symm.trans
    ((bundle_empty ..).symm.prod (Same.refl _))) |>.row _)

lemma issue_scope {B : Type} [CommRing B] [Algebra K B] (g : A →ₐ[K] B) (z : A) :
    issue g (scope p lo hi z) = scope p lo hi (g z) := by
  rw [scope,issue_mint]
  refine mint_eq (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  rintro ⟨j,k⟩
  change g ((scopeDev _ _ z).val (j,k)) = (scopeDev _ _ (g z)).val (j,k)
  rw [scope_val,scope_val,map_mul,map_natCast,map_pow]


variable {lo hi}

lemma via_scalar {D : Device S A} {c : ℝ} (h : Scalar p D c) :
    mint (sectorMarket p) D = coin c := by
  apply asset_ext
  intro R
  rw [← zero_add (coin c),run_coin,← mint_zero,run_mint,run_mint]
  exact h.bill R

lemma model_coin (F : Finset (Pair S)) {c : ℝ} (h : model p hi F = c) :
    mint (sectorMarket p) (modelDevice A hi F) = coin c :=
  via_scalar _ (h ▸ model_scalar ..)

lemma model_pulse (h : Low lo hi) :
    model p hi (∅ ∪ {lo}) = pulse p lo hi := by
  rw [Finset.empty_union]; exact model_wire _ _ _ h

lemma scope_zero (h : Low lo hi) :
    scope p lo hi (0:A) = coin (pulse p lo hi) := by
  rw [scope_mask,same (mask_zero ..)]
  exact model_coin _ _ (model_pulse _ h)

lemma pulse_le_scope (h : Low lo hi) (z : A) :
    coin (pulse p lo hi) ≤ scope p lo hi z := by
  rw [scope_mask, ← model_coin _ _ (model_pulse _ h)]
  exact via (mask_high ..)

lemma scope_supply (h : Low lo hi) (x y : A) :
    scope p lo hi (x+y) ≤ port p hi x + port p lo y + coin (pulse p lo hi) := by
  rw [scope_mask,← bank_singleton,← bank_singleton _ lo,
    ← Finset.insert_empty (a := hi),bank,bank,← mint_prod]
  exact via_fee fun R => model_pulse p h ▸ mask_bill_free ..


lemma scope_pay (h : Low lo hi) (z : A) :
    scope p lo hi z ≤ port p lo z + coin (pulse p lo hi) := by
  rw [add_comm, ← scope_zero (A:=A) _ h, scope_mask, scope_mask,
    ← bank_singleton, bank, ← mint_prod]
  nth_rw 1 [← zero_add z]
  exact via (mask_add_right ..)

lemma scope_via_stamp [Finite α] (h : Low lo hi) (hl : lo.score ≤ 0)
    {z : α → K} (hb : ∀ a, v (z a) ≤ 1) :
    scope p lo hi z ≤ stamp (sectorMarket p) lo.site z + coin (pulse p lo hi) :=
  (scope_pay _ h _).trans (add_le_add (stamp_port fun a _ => add_nonpos hl (Real.log_nonpos (v.nonneg _) (hb a))) le_rfl)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Transit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Surveying a scope in transit -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    {p : Price W v} {t : ℝ} {w : Window p t T}
    {A : Type} [CommRing A] [Algebra K A]

open Chip

private abbrev pairLayout (a b : S) :=
  (Layout.atom a ℕ).prod (Layout.atom b ℕ)

private lemma few (a b : S) : (pairLayout a b).supp.Finite :=
  (((Set.finite_singleton _).subset (Layout.supp_atom ..)).union
    ((Set.finite_singleton _).subset (Layout.supp_atom ..))).subset (Layout.supp_prod ..)

lemma convoy_scope {l l' r r' m m' : Pair S}
    (h : w.Paths l.site r.site m.site) (h' : w.Paths l'.site r'.site m'.site)
    (hs : m.score = (1-t)*l.score + t*r.score)
    (hs' : m'.score = (1-t)*l'.score + t*r'.score)
    (z : A) :
    Convoy w (scope p l l' z) (scope p r r' z) (scope p m m' z) 0 := by
  let s : Lane w := ⟨_,_,_,h⟩
  let s' : Lane w := ⟨_,_,_,h'⟩
  let d (a b : Pair S) := scopeDev ⟨s,a.score⟩ ⟨s',b.score⟩ z
  have bd (j k : ℕ) :
      (d m m').w (j,k) ≤ (1-t)*(d l l').w (j,k) + t*(d r r').w (j,k) := by
    simp [d,hs,hs']; exact le_of_eq (by ring)
  let g : Truck w A :=
    ⟨_,_,few s s',(d l l').val,_,_,_,(d l l').isScore,(d r r').isScore,(d m m').isScore,fun _ => bd ..⟩
  refine ⟨g,scopeDev m m' z,few ..,?_,?_,rfl,?_⟩
  · exact congrArg (mint _) (dev_congr (by rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]))
  · exact congrArg (mint _) (dev_congr (by rw [Layout.map_prod,Layout.map_atom,Layout.map_atom]))
  · rw [map_zero,add_zero]
    exact le_of_eq (congrArg (mint _) (dev_congr (by
      rw [Layout.map_prod,Layout.map_atom,Layout.map_atom,
        Layout.map_prod,Layout.map_atom,Layout.map_atom])))

lemma convoy_scope_refl (l r : Pair S) (z : A) :
    Convoy w (scope p l r z) (scope p l r z) (scope p l r z) 0 :=
  convoy_scope (w.paths_refl _) (w.paths_refl _) (by ring) (by ring) z

lemma convoy_stamp_refl {α B : Type} [Finite α] [Nonempty α] (l : S) (f : α → B) :
    Convoy w (stamp _ l f) (stamp _ l f) (stamp _ l f) 0 := by
  simpa using convoy_stamp (w:=w) ⟨_,_,_, w.paths_refl l⟩ f l
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Newton -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Newton decoding in one shot -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Polynomial Chip

private lemma tap_shift {A : Type} [CommRing A] [Algebra K A]
    (s : S) {b : ℝ} (hb : b ≤ 0) {x : K} (hv : v x ≤ 1) (z : A) :
    Device.Le p (tap s b (z - algebraMap K A x)) (tap s b z) := by
  refine (tap_sub ..).trans ((Device.Le.prod_right ?_ _).trans (prod_one ..).le)
  refine here_le_mul (here_tap ..) (here_pure ..) (fun _ => ()) (fun n => x^n) ?_ ?_
  · simp [Algebra.smul_def]
  · intro n _
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg _))
      (Real.log_nonpos (v.nonneg _) (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) hv))

variable [Fintype α]

/-- Product of differences. -/
def delta (x : α → K) (i : α) : K :=
  (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹

lemma delta_ne {x : α → K} (hx : Function.Injective x) (i : α) :
    delta x i ≠ 0 :=
  inv_ne_zero <| Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hx h.symm)

private def deg (i : α) (n : ℕ) (j : α) := if j = i then n else n+1

private def code (x : α → K) (i : α) (n : ℕ) : (α → K)[X] :=
  delta x i ^ (n+1) • ∏ j, (C x + Polynomial.X - algebraMap K _ (x j)) ^ deg i n j


private lemma code_coeff {x : α → K} (hx : Function.Injective x)
    (i : α) (n k : ℕ) (hk : k ≤ n) (a : α) :
    (code x i n).coeff k a = if k=n ∧ a=i then 1 else 0 := by
  let f := Pi.evalRingHom (fun _ : α => K) a
  have hf (z : K) : Polynomial.map f (algebraMap K _ z) = C z := by
    change Polynomial.map f (C _) = _
    rw [Polynomial.map_C]; rfl
  change f ((code x i n).coeff k) = _
  rw [← coeff_map, code,Algebra.smul_def, Polynomial.map_mul,hf,
      coeff_C_mul, Polynomial.map_prod]
  simp_rw [Polynomial.map_pow, Polynomial.map_sub, hf, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, show f x = x a from rfl]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), add_sub_cancel_left, coeff_X_pow_mul']
  by_cases e : a = i
  · subst a
    rw [show deg i n i = n by simp [deg]]
    split
    · have : k=n := by omega
      subst k
      rw [Nat.sub_self, ← constantCoeff_apply, map_prod]
      simp only [map_pow,map_sub,map_add]
      simp
      have hx' := delta_ne hx i
      rw [delta] at hx' ⊢
      rw [Finset.prod_congr rfl (show ∀ j ∈ Finset.univ.erase i,
        (x i - x j)^deg i n j = (x i - x j)^(n+1) from fun j hj => by
          rw [deg,ite_eq_right (Finset.mem_erase.mp hj).1])]
      simp only [ne_eq, inv_eq_zero] at hx'
      rw [Finset.prod_pow,← mul_pow, inv_mul_cancel₀ hx',one_pow]
    · simp [show k ≠ n by omega]
  · simp [deg,e, show ¬ n+1 ≤ k by omega]


private abbrev panel (x : α → K) (lo : Pair S) (c : ℝ) :=
  atom lo.site (fun i : α × ℕ => -c * i.2) (fun i => code x i.1 i.2)

private lemma supply_panel {x : α → K} (hv : ∀ i, v (x i) ≤ 1)
    {lo : Pair S} (hl : lo.score ≤ 0) {c}
    (hc : ∀ i, Real.log (v (delta x i)) - Nat.card α * lo.score ≤ c) :
    Device.Le p (panel x lo c) ((tap lo.site lo.score (C x + Polynomial.X)).bonus c) := by
  refine Device.Le.trans ?_ (((Device.stock_tap ..).pi_le
    (fun j => tap_shift p lo.site hl (hv j) _)).bonus c)
  refine here_le_mul (here_atom ..) ((here_pi fun j => here_tap ..).bonus _)
    (fun (i,n) j => deg i n j) (fun (i,n) => delta x i ^ (n+1)) (fun _ => rfl) ?_
  rintro ⟨i,n⟩ _
  change -c*n + Real.log (v (delta x i ^ (n+1))) ≤
    (∑ j, lo.score * deg i n j) + c
  have h : ∀ j, lo.score * ↑(n+1) ≤ lo.score * deg i n j :=
    fun j => mul_le_mul_of_nonpos_left (by norm_cast; unfold deg; split <;> omega) hl
  have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  have fee := mul_le_mul_of_nonneg_right (hc i) (Nat.cast_nonneg (n+1))
  rw [map_pow,Real.log_pow]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    Nat.cast_add,Nat.cast_one] at *
  linarith


def soften (lo : Pair S) (c : ℝ) : Pair S := ⟨lo.site,-c⟩

omit [Fintype α] in
private lemma soft_val (lo hi : Pair S) (c) (i k : ℕ) :
    (scopeDev (soften lo c) hi (0 : α → K)).val (i,k) = if k=i then 1 else 0 := by
  change ((C (0 : α → K) + Polynomial.X)^i).coeff k = _
  rw [map_zero, zero_add, coeff_X_pow]

private lemma decodes {x : α → K} (hx : Function.Injective x)
    (lo hi : Pair S) (c : ℝ) :
    labels (sectorMarket p) (.atom lo.site α) id +
      scope p (soften lo c) hi (0 : α → K) ≤
        mint (sectorMarket p) ((panel x lo c).row hi) := by
  rw [labels,post,scope,← mint_prod]
  refine via (le_deg _ _ (Equiv.prodAssoc ..).symm ?_ ?_
    (fun w => (w.2.2:ℝ)-w.2.1) ?_ ?_ ?_ ?_)
  · exact fun s _ _ h => ⟨fun e => Prod.ext (h.1 e) (h.2.1 e),h.2.2⟩
  · rintro ⟨i,n,k⟩; exact zero_add _
  · apply Layout.IsScore.sub
    · exact Layout.At.isScore (s:=hi.site) (fun _ _ h => congrArg _ (h.2.2 rfl))
    · exact Layout.At.isScore (s:=lo.site) (fun _ _ h => congrArg _ (h.2.1 rfl))
  · rintro ⟨i,n,k⟩ hk
    change _ * (scopeDev _ _ _).val (n,k) = _
    rw [soft_val,ite_eq_right,mul_zero]
    rintro rfl; exact hk (sub_self _)

  · rintro ⟨i,n,k⟩ hk
    have h : k<n := Nat.cast_lt.mp (sub_neg.mp hk)
    ext a
    change (code x i n).coeff k a = 0
    rw [code_coeff hx _ _ _ h.le, ite_eq_right (fun e => h.ne e.1)]
  · rintro ⟨i,n,k⟩ hk
    have h : k=n := Nat.cast_inj.mp (sub_eq_zero.mp hk)
    subst k
    change _ * (scopeDev _ _ _).val (n,n) = (code x i n).coeff n
    rw [soft_val, ite_eq_left rfl,mul_one]
    ext a
    change (if a=i then 1 else 0) = (code x i n).coeff n a
    rw [code_coeff hx _ _ _ le_rfl]
    simp


variable [Nonempty α]

lemma recovery {x : α → K} (hx : Function.Injective x) (hv : ∀ i, v (x i) ≤ 1)
    {lo hi : Pair S} (hl : lo.score ≤ 0) {c : ℝ}
    (hc : ∀ i, Real.log (v (delta x i)) - Nat.card α * lo.score ≤ c)
    (hs : Low (soften lo c) hi) :
    stamp (sectorMarket p) lo.site (@id α) + coin (pulse p (soften lo c) hi) ≤
      scope p lo hi x + coin c := by
  rw [stamp_eq,← scope_zero (A:=α → K) p hs]
  refine (decodes p hx lo hi c).trans (le_trans (via ((supply_panel p hv hl hc).row hi)) ?_)
  rw [same (row_bonus ..),mint_bonus]
  exact le_rfl

omit [Fintype α] [Nonempty α] in
lemma pre_scope {β : Type} (f : β → α) (lo hi : Pair S) (x : α → K) :
    pre f (scope p lo hi x) = scope p lo hi (x ∘ f) :=
  issue_scope ..

lemma recover {x : α → K} (hx : Function.Injective x) (hv : ∀ i, v (x i) ≤ 1)
    {lo hi : Pair S} (hl : lo.score ≤ 0) {c : ℝ}
    (hc : ∀ i, Real.log (v (delta x i)) - Nat.card α * lo.score ≤ c)
    (hs : Low (soften lo c) hi)
    {β : Type} [Finite β] [Nonempty β] (f : β → α) :
    stamp (sectorMarket p) lo.site f + coin (pulse p (soften lo c) hi) ≤
      scope p lo hi (x ∘ f) + coin c := by
  simpa [pre_scope] using pre_le_pre f (recovery p hx hv hl hc hs)


/-- Alphabet coded integrally with unit differences. -/
structure UnitCode (v : AbsoluteValue K ℝ) (x : α → K) : Prop where
  small (a) : v (x a) ≤ 1
  unit {a b} : a ≠ b → v (x a - x b) = 1

omit [Fintype α] [Nonempty α] in
lemma UnitCode.inj {x : α → K} (h : UnitCode v x) : Function.Injective x := by
  intro a b he
  by_contra ne
  simpa [he] using h.unit ne

omit [Nonempty α] in
lemma UnitCode.delta {x : α → K} (h : UnitCode v x) (a) : v (delta x a) = 1 := by
  rw [Aero.delta,map_inv₀,map_prod,Finset.prod_eq_one,inv_one]
  exact fun _ hm => h.unit (Ne.symm (Finset.mem_erase.mp hm).1)

lemma stamp_decode {x : α → K} (h : UnitCode v x) (u : Pair S) (hu : u.score ≤ 0) :
    stamp (sectorMarket p) u.site (@id α) ≤ port p u x + coin (-u.score * Nat.card α) := by
  let r : Pair S := ⟨u.site,1⟩
  have h0 : u.score < r.score := hu.trans_lt zero_lt_one
  have hc (a) : Real.log (v (delta x a)) - Nat.card α * u.score ≤ -u.score * Nat.card α := by
    rw [h.delta,Real.log_one]
    exact le_of_eq (by ring)
  have hn := recovery p h.inj h.small hu hc (hi:=r) (Or.inl (by
    exact (neg_nonpos.mpr (mul_nonneg (neg_nonneg.mpr hu) (Nat.cast_nonneg _))).trans_lt zero_lt_one))

  have hg := scope_pay p (Or.inl h0) x
  simpa [pulse,r,soften,hingeCost] using hn.trans (add_le_add_left hg _)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Alphabet -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Integral unit-separated alphabets -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Polynomial

variable [IsAlgClosed K]

private lemma freshUnit (hv : IsNonarchimedean v) (s : Finset α)
    (x : α → K) (hx : ∀ i ∈ s, v (x i) ≤ 1) :
    ∃ y, v y ≤ 1 ∧ ∀ i ∈ s, v (y-x i) = 1 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,by simp,by simp⟩
  have hd : 0 < ((∏ i ∈ s, (Polynomial.X - C (x i))) - C 1).natDegree := by
    rw [natDegree_sub_C,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simpa [natDegree_X_sub_C] using hs.card_pos
  obtain ⟨y,h⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
  simp only [IsRoot.def, eval_sub, eval_prod, eval_X, eval_C, sub_eq_zero] at h
  have h1 : ∏ i ∈ s, v (y-x i) = 1 := by rw [← map_prod,h,map_one]
  have hy : v y ≤ 1 := by
    by_contra! hy
    have e (i) (hi : i ∈ s) : v (y-x i) = v y := by
      have lt : v (-x i) < v y := by simpa using (hx i hi).trans_lt hy
      rw [sub_eq_add_neg,hv.add_eq_max_of_ne v.map_neg lt.ne',max_eq_left lt.le]
    rw [Finset.prod_congr rfl e,Finset.prod_const] at h1
    exact (one_lt_pow₀ hy hs.card_pos.ne').ne' h1

  have hu (i) (hi : i ∈ s) : v (y-x i) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (hv ..).trans (max_le hy (by simpa using hx i hi))
  refine ⟨y,hy,fun i hi => le_antisymm (hu i hi) ?_⟩
  rw [← h1, ← Finset.mul_prod_erase _ _ hi]
  exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _)
    (fun _ hj => hu _ (Finset.mem_of_mem_erase hj)))

lemma UnitCode.exists_code (hv : IsNonarchimedean v) (α : Type) [Finite α] :
    ∃ x : α → K, UnitCode v x := by
  let := Fintype.ofFinite α
  have go (s : Finset α) : ∃ x : α → K, (∀ i ∈ s, v (x i) ≤ 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (x i - x j) = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp,by simp⟩
    | insert i s hi ih =>
      obtain ⟨x,h,g⟩ := ih
      obtain ⟨y,hy,u⟩ := freshUnit hv s x h
      have ne {j} (hj : j ∈ s) : j ≠ i := by rintro rfl; exact hi hj
      refine ⟨Function.update x i y, ?_⟩
      simp only [Finset.forall_mem_insert,Function.update_self]
      refine ⟨⟨hy,fun _ hj => by simpa [ne hj] using h _ hj⟩,
        ⟨by simp, fun _ hj _ => by simpa [ne hj] using u _ hj⟩,
        fun j hj => ?_⟩

      rw [Function.update_of_ne (ne hj)]
      refine ⟨fun _ => ?_, fun k hk => by simpa [ne hk] using g j hj k hk⟩
      rw [← v.map_neg, neg_sub]
      exact u _ hj
  obtain ⟨x,h,g⟩ := go Finset.univ
  exact ⟨x,fun _ => h _ (Finset.mem_univ _),fun {_ _} => g _ (Finset.mem_univ _) _ (Finset.mem_univ _)⟩
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
