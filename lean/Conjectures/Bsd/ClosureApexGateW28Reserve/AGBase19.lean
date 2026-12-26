import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase08
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_DeskTheory_Credit
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase06

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_DeskTheory_API -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory

open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene}

abbrev plain : Flow.Ports where
  Label := PEmpty
  Val := fun _ ↦ Unit

/-- Which probes are available at this place. -/
abbrev ports (S : Scene) : Option (FinPlace K) → Flow.Ports
  | none => plain
  | some v => {
      Label := WLabel S
      Val := fun _ ↦ Ainf v.1
    }

/-- Exact read tests. -/
abbrev Exact := Test plain

/-- Archimedean read tests for the coupon mechanism. -/
abbrev Ticket (K α : Type) [Field K] := Arch K → Exact α

/-- Place weight. -/
def wt (K : Type) [Field K] [NumberField K] : ℝ := (Module.finrank ℚ K : ℝ)⁻¹


/-- Data of a pressure flow. -/
structure Setup (K : Type) [Field K] [NumberField K] (S : Scene) where
  carrier : Type → Type 1
  finite {α} (x : carrier α) : Finite α
  nonempty {α} (x : carrier α) : Nonempty α
  liquid {α} : carrier α → Ticket K α → ℝ
  cost (v : Option (FinPlace K))
    (I : Type) [Fintype I] (α : I → Type) (x : ∀ i, carrier (α i))
    (Ω : Type) (e : Ω ≃ ∀ i, α i)
    (s : I → ℝ) (t : Test (ports S v) Ω) : ℝ
  ray {α} : carrier α → S.Site → Prop
  world {α} : carrier α → (v : FinPlace K) → World S v.1 α

def Desk (P : Setup K S) (α : Type) := P.carrier α

variable {P : Setup K S} {α β γ A B : Type}

namespace Desk

variable (x : Desk P α)

lemma finite : Desk P α → Finite α := P.finite

lemma nonempty : Desk P α → Nonempty α := P.nonempty

/-- Ticket price. -/
def liquid : Ticket K α → ℝ := P.liquid x
/-- Height. -/
def ht := x.liquid 0

def world (v : FinPlace K) : World S v.1 α := P.world x v

/-- All-place persistence. -/
def Carries (f : α → A) (y : Desk P β) (g : β → A) : Prop :=
  ∀ v, (x.world v).Carries f (y.world v) g

end Desk

/-- Flow presentation: bundles desks with alphabet. -/
abbrev Setup.flow (P : Setup K S) : Flow where
  V := FinPlace K
  weight _ := wt K
  ports := ports S
  Desk := (α : Type) × Desk P α
  Sym := Sigma.fst
  inh d := d.2.nonempty
  fin d := d.2.finite
  ht d := d.2.ht
  cost v I _ d := P.cost v I (fun i => (d i).1) (fun i => (d i).2)

namespace Desk

variable (x : Desk P α)

abbrev bundle : P.flow.Desk := ⟨α, x⟩

abbrev ctx : Ctx P.flow := .single x.bundle

/-- Entropy on signals. -/
abbrev H (f : α → A) := x.ctx.ent f

/-- Entropy on the entire symbol. -/
abbrev e := x.H id

/-- Entropy domination, with independent spectators. -/
abbrev Dom (f : α → A) (y : Desk P β) (g : β → A) : Prop :=
  x.ctx.Dom f y.ctx g

end Desk

/-- Regard a plain read as a read in the possibly richer language. -/
def widenRead {J : Flow.Ports} : Read plain α → Read J α
  | ⟨d, .exact _, f⟩ => .exact d f
  | ⟨_, .probe p, _⟩ => p.elim

def widen {J : Flow.Ports} : Exact α →+ Test J α where
  toFun t := t.reads.map widenRead
  map_zero' := rfl
  map_add' _ _ := Multiset.map_add _ _ _

@[simp]
lemma widen_exact {J : Flow.Ports} (d : ℝ) (f : α → A) :
    widen (Test.exact d f) = (Test.exact d f : Test J α) := rfl

/-! ## Probe soundness -/

/-- Probe label for a band. -/
abbrev bandLabel (F : Frame S) (b : Band) (k : ℕ) : WLabel S where
  F := F
  U := F.slab b
  cell := F.slab_cell b
  pos := ⟨b.a, b.b, b.pos, subset_rfl⟩
  k := k

/-- One world attesting to the price rules. `t` is the test installed;
`h` is an anchor no higher than all starts. -/
structure Sound (c : Ctx P.flow) (v : FinPlace K) (s : c.I → ℝ)
    (t : Test (ports S (some v)) c.Ω) (h : ℝ) (w : World S v.1 c.Ω) : Prop where
  forward : w.Forward
  carry (i) : ((c.desk i).2.world v).Carries id w (c.sym i)
  exact {d : ℝ} {A : Type} {f : c.Ω → A} :
    Read.exact d f ∈ t + c.reveals s →
      ∀ (g : A → Ainf v.1) (l : WLabel S), w.Hit l 0 (d-h) (g ∘ f)
  probe {d l f} : Read.probe d l f ∈ t → w.Hit l 0 (d-h) f
  /-- Increment bound, also in any context of additional tests (same-world criterion). -/ add_probe (u : Test (ports S (some v)) c.Ω)
    (d : ℝ) (l : WLabel S) (f : c.Ω → Ainf v.1)
    (a b : ℝ) (m : ℕ) (hm : m ≤ l.k) (hab : ∀ q ∈ l.U, 0 ≤ a + q.fst * b) :
    w.Hit {l with k := m} 0 (d-h) f →
    w.Hit l (-a) (d-h-b) f →
      c.Q (some v) s (t+u+Test.probe d l f) ≤
        c.Q (some v) s (t+u) +
        ((l.k-m:ℕ) : ℝ) * (l.F.mass l.U * a + l.F.moment l.U * b)
  /-- Bound for a digit test. -/ add_digit (u : Test (ports S (some v)) c.Ω)
    (d : ℝ) (F : Frame S) (b : Band) (k : ℕ) (f : c.Ω → ℤ) :
    b.a * (v.1.val:ℝ) = b.b →
    h ≤ d →
    w.Hit (bandLabel F b k) 0 (d-h) (fun x => (f x : Ainf v.1)) →
      c.Q (some v) s
        (t+u+Test.exact d (fun x => (f x : ZMod (v.1.val ^ k)))) ≤ c.Q (some v) s (t+u)

/-- The probe price axioms and cold asymptotic rule. -/
class Probing (P : Setup K S) : Prop where
  sound (c : Ctx P.flow) (v : FinPlace K) (s) (t) (h) :
    (∀ i, h ≤ s i) → ∃ w, Sound c v s t h w
  single {α : Type} (x : Desk P α) (v : FinPlace K) :
    Sound x.ctx v 0 0 0 (x.world v)
  quiet {α : Type} (x : Desk P α) (v : FinPlace K) :
    (x.world v).Quiet id → x.e = 0
  cold (c : Ctx P.flow) (v : FinPlace K) (s : c.I → ℝ) (t : Exact c.Ω) :
    Tendsto (fun r : ℝ =>
      c.Q (some v) (r • s) (widen (t.retime (r * ·))) / r)
      atTop (𝓝 (c.Q none s t))
  scale (c : Ctx P.flow) (s : c.I → ℝ) (t : Exact c.Ω) {r : ℝ} (hr : 0 ≤ r) :
    c.Q none (r • s) (t.retime (r * ·)) = r * c.Q none s t

/-! ## Reveal and price grades -/

/-- Vanishing on the positive side, on a particular signal. -/
def Desk.Vanish (x : Desk P α) (f : α → A) : Prop :=
  ∀ (v : FinPlace K) (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
    ∀ g : A → Ainf v.1, (x.world v).proj F U (g ∘ f) = 0

/-- A kernel desk `k` and an assigned packet price `r`. -/
structure Kernel (x : Desk P α) (f : α → A) (k : Desk P α) (r : ℝ) : Prop where
  dom : k.Dom id x id
  carry : x.Carries id k id
  e : k.e = x.e - x.H f
  trivial : k.H f = 0
  vanish : k.Vanish f
  nonneg : 0 ≤ r
  subgradient (d : ℝ) (hd : 0 ≤ d) (t : Exact α) :
    d * x.H f + k.ctx.Q none 0 t ≤ x.ctx.Q none 0 (t + Test.exact d f)
  budget (t : Ticket K α) (d : Arch K → ℝ) (hd : ∀ w, 0 ≤ d w) (a : Request P.flow) :
    k.liquid t + r + a.rebate x.ctx f + wt K * (∑ w, d w * x.H f) ≤
      x.liquid (fun w => t w + Test.exact (d w) f)

/-- Attaining the assigned packet price to within ε. -/
structure Block (x : Desk P α) (f : α → A) (r ε : ℝ) where
  I : Type
  [fintype : Fintype I]
  [nonempty : Nonempty I]
  y : Desk P (I → Set.range f)
  carry (i : I) : x.Carries f y (fun z => z i)
  dom : y.ctx.Dom id
    (.ofFamily (fun _ : I => x.bundle))
    (fun z i => Set.rangeFactorization f (z i))
  e : y.e = Fintype.card I * x.H f
  ht : y.ht ≤ Fintype.card I * (r + ε)

instance {d : Desk P α} {f : α → A} {r ε : ℝ} (x : Block d f r ε) : Fintype x.I := x.fintype
instance {d : Desk P α} {f : α → A} {r ε : ℝ} (x : Block d f r ε) : Nonempty x.I := x.nonempty

/-- An unblocked packet. -/
structure Image (x : Desk P α) (f : α → A) (y : Desk P (Set.range f)) : Prop where
  carry : x.Carries f y Subtype.val
  dom : y.Dom Subtype.val x f
  e : y.e = x.H f
  ht : y.ht ≤ x.ht

/-- Fusion of a family of desks at their ports. -/
structure Merge (c : Ctx P.flow) (x : Desk P c.Ω) : Prop where
  carry (i) : (c.desk i).2.Carries id x (c.sym i)
  H {A : Type} (f : c.Ω → A) : x.H f = c.ent f
  joint (z : Ctx P.flow) (v : Option (FinPlace K)) (d : ℝ) (s : z.I → ℝ)
    (t : Test (ports S v) (c.Ω × z.Ω)) :
    (x.ctx.prod z).Q v (Sum.elim (fun _ => d) s) t =
      (c.prod z).Q v (Sum.elim (fun _ => d) s) t
  liquid (t : ∀ i, Ticket K (c.desk i).1) :
    x.liquid (fun w => ∑ i, (t i w).pull (c.sym i)) ≤
      ∑ i, (c.desk i).2.liquid (t i)

/-- Grades, merges, and coupon laws. -/
class Grading (P : Setup K S) : Prop where
  [laws : Flow.Laws P.flow]
  fresh (α : Type) [Nonempty α] [Finite α] :
    ∃ x : Desk P α, x.e = Real.log (Nat.card α) ∧ x.ht = 0
  liquid {α : Type} (x : Desk P α) {t u : Ticket K α} :
    (∀ w, t w ≤ u w + Test.exact 0 id) → x.liquid t ≤ x.liquid u
  merge (c : Ctx P.flow) : ∃ x, Merge c x
  image {α A : Type} (x : Desk P α) (f : α → A) : ∃ y, Image x f y
  reveal {α A : Type} (x : Desk P α) (f : α → A) :
    ∃ k r, Kernel x f k r ∧ ∀ ε > 0, Nonempty (Block x f r ε)

instance [Grading P] : Flow.Laws P.flow := Grading.laws

/-! ## Angular -/

/-- Wall support on the spectrum of a signal. `strict` separation is uniform.
We include cells near zero horizontal. -/
def Desk.Wall (x : Desk P α) (F : Frame S) (n : F.M) (f : α → A) : Prop :=
  ∀ (v : FinPlace K) (U : Set F.M), IsCell U → HBd U →
    (∃ b > 0, ∀ q ∈ U, b ≤ ⟪n,q⟫) →
    ∀ g : A → Ainf v.1, (x.world v).proj F U (g ∘ f) = 0

/-- Single flank cost fraction. -/
def flankFee (F : Frame S) (n : F.M) := (1 + n.fst / ‖n‖) / 2

/-- Sensorless continuation with one flank. -/
structure Flank (x : Desk P α) (F : Frame S) (n : F.M)
    (f : α → A) (y : Desk P α) : Prop where
  dom : y.Dom id x id
  carry : x.Carries id y id
  liquid (t) : y.liquid t ≤ x.liquid t
  wall : y.Wall F n f
  loss : x.e - y.e ≤ flankFee F n * Config.rangeLog f

/-- Chamber of momenta. -/
def chamber (F : Frame S) (N : Finset F.M) : Set F.M :=
  {q | 0 < q.fst ∧ ∀ n ∈ N, ⟪n,q⟫ < 0}

def chamberWeight (F : Frame S) (N : Finset F.M) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ∫ q in chamber F N, q.fst ∂(ProbabilityTheory.stdGaussian F.M)

/-- A certified ray. Only used for the common-wall entropy bound. -/
def Desk.Ray (x : Desk P α) (p : S.Site) : Prop := P.ray x p

/-- Stronger wall support off zero horizontal, even for cells coming
arbitrarily close to the wall. -/
def Desk.Confinement (x : Desk P α) (F : Frame S) (n : F.M) (f : α → A) : Prop :=
  ∀ (v : FinPlace K) (U : Set F.M), IsCell U → PosBand U →
    (∀ q ∈ U, 0 ≤ ⟪n,q⟫) →
    ∀ g : A → Ainf v.1, (x.world v).proj F U (g ∘ f) = 0

structure Chamber (x : Desk P α) (F : Frame S) (N : Finset F.M) : Prop where
  ht : x.ht = 0
  e : x.e = chamberWeight F N * Real.log (Nat.card α)
  ray : ∀ n ∈ N, x.Ray (F.site n)
  wall : ∀ n ∈ N, x.Confinement F n id

class Angular (P : Setup K S) : Prop where
  flank {α A : Type} (x : Desk P α) (F : Frame S) (n : F.M)
    (hn : n ≠ 0) (f : α → A) : ∃ y, Flank x F n f y
  scale_ray {α : Type} (x : Desk P α) {p} {t : ℝ} (ht : 0 < t) :
    x.Ray p → x.Ray (t • p)
  chamber (α : Type) [Nonempty α] [Finite α] (F : Frame S)
    (N : Finset F.M) (hn : 0 ∉ N) :
    ∃ x : Desk P α, Chamber x F N
  common (c : Ctx P.flow) (F : Frame S) (N : Finset F.M) (hn : 0 ∉ N)
    (h : ∀ i, ∀ n ∈ N, (c.desk i).2.Ray (F.site n)) {A : Type} (f : c.Ω → A) :
    c.ent f ≤ chamberWeight F N * Config.rangeLog f

/-! ## Sensor actions -/

/-- Simple tag on a radial band, at every finite place. -/
def Desk.Tag (x : Desk P α) (b : Band) (f : α → 𝓞 K) : Prop :=
  ∀ (v : FinPlace K) (F : Frame S) (j : Band), j.Inside b →
    (x.world v).Tag F (F.slab j) v.2 1 f

/-- Uniform joint reductions at one prime; maps `z` witness that the
reductions land in the prime field. -/
def Spread {I : Type} (v : FinPlace K) (f : I → α → 𝓞 K) : Prop :=
  ∃ z : α → I → ZMod v.1.val,
    (∀ i x, ‖v.2 (f i x) - (z x i).val‖ < 1) ∧
    ∀ a b, Nat.card {x // z x = a} = Nat.card {x // z x = b}

/-- A marker output. The estimate applies for cues with `σ`-dependent target types. -/
structure Marker {I : Type} [Fintype I] (x : Desk P α) (b : I → Band)
    (f : I → α → 𝓞 K) : Prop where
  tag (i) : x.Tag (b i) (f i)
  e : x.e = Real.log (Nat.card α) - ∑ i, (b i).ell
  liquid {U : Arch K → Type} (r : ∀ σ, α → U σ) (d : Arch K → ℝ) (hd : ∀ σ, 0 < d σ)
    (c : ∀ σ, Config.Cert b f (r σ) σ (d σ)) :
    x.liquid (fun σ => Test.exact (d σ) (r σ)) ≤
      wt K * ∑ σ, (d σ * Config.rangeLog (r σ) + (c σ).bound)

/-- A slightly larger band. -/
def expand (b : Band) (k : ℝ) (hk : 1 < k) : Band where
  a := b.a / k
  b := b.b * k
  pos := div_pos b.pos (lt_trans zero_lt_one hk)
  lt := lt_trans (div_lt_self b.pos hk) (b.lt.trans (lt_mul_of_one_lt_right b.pos' hk))

/-- Cost per reward distance in the valuation estimate. -/
def factor (b : Band) (k : ℝ) := b.b + (b.b - b.a)/2/(k-1)

/-- Norm on one projected radial piece, ghost 0 (we spell out the frame). -/
def radialNorm (x : Desk P α) (v : FinPlace K) (F : Frame S) (j : Band)
    (f : α → 𝓞 K) : ℝ :=
  ‖(x.world v).M.act.e F (F.slab j) ((x.world v).x.val fun a => v.2 (f a))‖

/-- Admissible sensor reward at this place. -/
def Reward (x : Desk P α) (b : Band) (f : α → 𝓞 K) (v : FinPlace K) (r : ℝ) : Prop :=
  r = 0 ∨ 0 < r ∧ ∃ (k : ℝ) (hk : 1 < k) (F : Frame S),
    radialNorm x v F (expand b k hk) f ≤ Real.exp (-(factor b k * r))

/-- Archimedean log size bound. -/
def Width (f : α → 𝓞 K) (h : ℝ) : Prop :=
  ∀ (σ : Arch K) (a), ‖σ (f a)‖ ≤ Real.exp h

structure SensorStep (x : Desk P α) (b : Band) (f : α → 𝓞 K) (y : Desk P α) : Prop where
  dom : y.Dom id x id
  carry : x.Carries id y id
  tag : y.Tag b f
  loss : x.e - y.e ≤ b.ell
  ht (h β : ℝ) (h0 : 0 ≤ h) (hf : Width f h) (hβ : 1 ≤ β)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ) (hr : ∀ v ∈ s, Reward x b f v (r v)) :
    y.ht - x.ht ≤
      (x.e - y.e) * ((h+β)/b.a - wt K * ∑ v ∈ s, r v) + 100 * Real.exp (-β) / b.a

class Sensors (P : Setup K S) : Prop where
  cap {α I : Type} [Fintype I] (x : Desk P α) (v : FinPlace K)
    (b : I → Band) (f : I → α → 𝓞 K)
    (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ))
    (hs : Spread v f) (htag : ∀ i, x.Tag (b i) (f i)) :
    x.e ≤ Real.log (Nat.card α) - ∑ i, (b i).ell
  marker {α I : Type} [Nonempty α] [Finite α] [Fintype I] (v : FinPlace K)
    (b : I → Band) (f : I → α → 𝓞 K)
    (hb : ∀ i, (b i).b ≤ (b i).a * (v.1.val:ℝ))
    (hs : Spread v f) : ∃ x : Desk P α, Marker x b f
  sensor {α : Type} (x : Desk P α) (b : Band) (f : α → 𝓞 K) :
    ∃ y, SensorStep x b f y

/-- Pressure package through finite-stage sensing and flows.
Further harvesting consequences are packaged separately. -/
class Laws (P : Setup K S) : Prop extends
    Probing P, Grading P, Angular P, Sensors P

end OAI.NumberTheory.RankCircuits.DeskTheory
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Aperture -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open ProbabilityTheory MeasureTheory Filter Topology Spectrum
open scoped RealInnerProductSpace Classical

namespace Aperture
open Gaussian

variable {S : Scene} (F : Frame S) (N : Finset F.M)

/-- Two parallel rows along the wall directions; plus two central
positions. -/
def tips (t u b : ℝ) : Finset F.M :=
  insert (b • F.H) <| insert 0 <|
    N.image (fun n => t • n) ∪ N.image (fun n => t • n + u • F.H)

lemma nonempty (t u b) : (tips F N t u b).Nonempty :=
  Finset.insert_nonempty ..

def rise (q : F.M) := max 0 q.fst

private lemma max_heights (y h : ℝ) (hh : 0 ≤ h) (q : F.M) (z : ℝ) :
    y + h * rise F q ≤ z ↔ y ≤ z ∧ y + h*q.fst ≤ z := by
  rw [rise, mul_max_of_nonneg _ _ hh, add_max, mul_zero, add_zero, max_le_iff]

private lemma tips_le (t u b : ℝ) (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M) (z) :
    support (tips F N t u b) q ≤ z ↔
      b * rise F q ≤ z ∧ ∀ n ∈ N, t*⟪n,q⟫ + u * rise F q ≤ z := by
  rw [support_le (nonempty ..)]
  rw [← zero_add (b * rise F q), max_heights _ _ b hb]
  simp only [tips, Finset.forall_mem_insert, Finset.forall_mem_union,
    Finset.forall_mem_image, inner_add_left, real_inner_smul_left, Frame.inner_H,
    inner_zero_left, zero_add, max_heights _ _ u hu, forall_and, and_assoc]
  exact and_left_comm

private def diff (t u b : ℝ) (q : F.M) :=
  support (tips F N t u b) q - t * support (insert 0 N) q

private lemma supp_bounds (q : F.M) :
    0 ≤ support (insert 0 N) q ∧ ∀ n ∈ N, ⟪n,q⟫ ≤ support (insert 0 N) q :=
  ⟨(inner_zero_left q).symm.le.trans (le_support (Finset.mem_insert_self ..) q),
   fun _ h => le_support (Finset.mem_insert_of_mem h) q⟩

private lemma bound {t u b : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M) :
    ‖diff F N t u b q‖ ≤ max b u * rise F q := by
  have rp : 0 ≤ rise F q := le_max_left ..
  have nn : 0 ≤ diff F N t u b q := by
    have e := (tips_le F N t u b hu hb q _).mp le_rfl
    obtain ⟨n,r,h⟩ := attains (Finset.insert_nonempty 0 N) q
    rw [diff, sub_nonneg, h]
    rcases Finset.mem_insert.mp r with rfl|hn
    · rw [inner_zero_left,mul_zero]; exact (mul_nonneg hb rp).trans e.1
    · exact (le_add_of_nonneg_right (mul_nonneg hu rp)).trans (e.2 n hn)
  obtain ⟨p,m⟩ := supp_bounds F N q
  rw [Real.norm_of_nonneg nn, diff, sub_le_iff_le_add', tips_le _ _ _ _ _ hu hb]
  constructor
  · exact (mul_le_mul_of_nonneg_right (le_max_left ..) rp).trans
      (le_add_of_nonneg_left (mul_nonneg ht p))
  · exact fun _ r => add_le_add (mul_le_mul_of_nonneg_left (m _ r) ht)
      (mul_le_mul_of_nonneg_right (le_max_right ..) rp)

private lemma shadow {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M)
    (back : ∀ n ∈ N, ⟪n,q⟫ < 0) :
    ∀ᶠ t in atTop, diff F N t u b q = b * rise F q := by
  have zero : support (insert 0 N) q = 0 := by
    refine le_antisymm ?_ (supp_bounds F N q).1
    rw [support_le (Finset.insert_nonempty ..),Finset.forall_mem_insert]
    exact ⟨(inner_zero_left q).le,fun n r => (back n r).le⟩
  have ev : ∀ᶠ t in atTop, ∀ n ∈ (N : Set F.M),
      t*⟪n,q⟫ + u*rise F q ≤ b*rise F q := by
    refine (eventually_all_finite N.finite_toSet).mpr fun n r => ?_
    filter_upwards [eventually_ge_atTop ((u*rise F q-b*rise F q)/(-⟪n,q⟫))] with t ht
    linarith only [(div_le_iff₀ (neg_pos.mpr (back n r))).mp ht]
  filter_upwards [ev] with t e
  rw [diff,zero,mul_zero,sub_zero]
  exact le_antisymm ((tips_le _ _ _ _ _ hu hb ..).mpr ⟨le_rfl,e⟩)
    ((tips_le F N t u b hu hb q _).mp le_rfl).1

private lemma lit {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (q : F.M)
    (pos : 0 < support (insert 0 N) q) :
    ∀ᶠ t in atTop, diff F N t u b q = u * rise F q := by
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop ((b*rise F q-u*rise F q)/support (insert 0 N) q)] with t ht e
  rw [diff, sub_eq_iff_eq_add']
  apply le_antisymm
  · rw [tips_le _ _ _ _ _ hu hb]
    exact ⟨sub_le_iff_le_add.mp ((div_le_iff₀ pos).mp e),
      fun _ r => add_le_add (mul_le_mul_of_nonneg_left ((supp_bounds F N q).2 _ r) ht) le_rfl⟩
  · obtain ⟨n,r,z⟩ := attains (Finset.insert_nonempty 0 N) q
    rcases Finset.mem_insert.mp r with rfl|r
    · rw [z,inner_zero_left] at pos
      exact (lt_irrefl _ pos).elim
    rw [z]
    exact ((tips_le F N t u b hu hb q _).mp le_rfl).2 n r

def screen (q : F.M) : ℝ :=
  (chamber F N).indicator (fun q => q.fst) q

private lemma diff_lim (n0 : 0 ∉ N) {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    ∀ᵐ q ∂stdGaussian F.M, Tendsto (fun t => diff F N t u b q)
      atTop (𝓝 (u*(rise F q - screen F N q) + b*screen F N q)) := by
  have ae : ∀ᵐ q ∂stdGaussian F.M, ∀ n ∈ (N : Set F.M), ⟪n,q⟫ ≠ 0 :=
    (eventually_all_finite N.finite_toSet).mpr fun n r =>
      projection_ae (by rintro rfl; exact n0 r)
  filter_upwards [ae] with q nz
  refine tendsto_const_nhds.congr' ?_
  by_cases back : ∀ n ∈ N, ⟪n,q⟫ < 0
  · have eq : screen F N q = rise F q := by
      rcases le_or_gt q.fst 0 with h|h
      · rw [screen, Set.indicator_of_notMem (show q ∉ chamber F N from
          fun e => h.not_gt e.1), rise,max_eq_left h]
      · rw [screen, Set.indicator_of_mem (show q ∈ chamber F N from ⟨h,back⟩),
          rise,max_eq_right h.le]
    filter_upwards [shadow F N hu hb q back] with t e
    rw [e,eq,sub_self,mul_zero,zero_add]
  · have eq : screen F N q = 0 :=
      Set.indicator_of_notMem (show q ∉ chamber F N from fun e => back e.2) _
    push Not at back
    obtain ⟨n,r,p⟩ := back
    have pos := (p.lt_of_ne (nz n r).symm).trans_le ((supp_bounds F N q).2 n r)
    filter_upwards [lit F N hu hb q pos] with t e
    rw [e,eq,sub_zero,mul_zero,add_zero]

lemma measurableSet_chamber : MeasurableSet (chamber F N) := by
  have fst : Continuous (fun q : F.M => q.fst) := by
    simp_rw [← F.inner_H]
    fun_prop
  have e : chamber F N = {q : F.M | 0 < q.fst} ∩
      ⋂ n : N, {q : F.M | ⟪(n:F.M),q⟫ < 0} := by
    ext
    simp [chamber]
  rw [e]
  exact (measurableSet_lt measurable_const fst.measurable).inter
    (.iInter (fun n => measurableSet_lt (by fun_prop) measurable_const))

def litWeight : ℝ :=
  Real.sqrt (2*Real.pi) * ∫ q, rise F q - screen F N q ∂stdGaussian F.M

theorem tips_limit (n0 : 0 ∉ N) {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) :
    Tendsto (fun t => gwidth (tips F N t u b) - t*gwidth (insert 0 N)) atTop
      (𝓝 (u * litWeight F N + b * chamberWeight F N)) := by
  let μ := stdGaussian F.M
  have fst : Integrable (fun q : F.M => q.fst) μ := by
    simp_rw [← F.inner_H]
    exact integ _
  have r : Integrable (rise F) μ := (integrable_const _).sup fst
  have s : Integrable (screen F N) μ := fst.indicator (measurableSet_chamber F N)
  let k := Real.sqrt (2*Real.pi)
  have eq (t) : gwidth (tips F N t u b) - t*gwidth (insert 0 N) =
      k * ∫ q, diff F N t u b q ∂μ := by
    unfold diff k μ
    rw [width_eq,width_eq,integral_sub (integrable _) ((integrable _).const_mul t),
      integral_const_mul]
    ring
  have hz : u * litWeight F N + b * chamberWeight F N =
      k * ∫ q, u * (rise F q - screen F N q) + b * screen F N q ∂μ := by
    rw [integral_add ((r.sub' s).const_mul u) (s.const_mul b), integral_const_mul,
      integral_const_mul]
    have si : (∫ q, screen F N q ∂μ) = ∫ q in chamber F N, q.fst ∂μ :=
      integral_indicator (measurableSet_chamber F N)
    rw [si]
    unfold litWeight chamberWeight k μ
    ring
  rw [hz]
  simp_rw [eq]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (r.const_mul (max b u)) (diff_lim F N n0 hu hb))
  · exact Eventually.of_forall fun t => ((integrable (tips F N t u b)).sub
      ((integrable (insert 0 N)).const_mul t)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact Eventually.of_forall (bound F N ht hu hb)

lemma tips_zero (t b) :
    tips F N t 0 b = insert (b • F.H) (insert 0 (N.image (fun n => t • n))) := by
  simp only [tips, zero_smul, add_zero, Finset.union_idempotent]

def rays (t : ℝ) := insert 0 (N.image (fun n => t • n))

lemma margin (n0 : 0 ∉ N) :
    Tendsto (fun t => gwidth (insert F.H (rays F N t)) - gwidth (rays F N t))
      atTop (𝓝 (chamberWeight F N)) := by
  have lim := (tips_limit F N n0 le_rfl zero_le_one).sub
    (tips_limit F N n0 le_rfl le_rfl)
  simpa only [rays,tips_zero,one_smul,zero_smul,Finset.insert_idem,sub_sub_sub_cancel_right,
    zero_mul,zero_add,one_mul,sub_zero] using lim

end Aperture

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Core -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits


namespace Flow.Ctx.Dom

variable {F : Flow} {A B : Type} {c d e : Ctx F}
  {f : c.Ω → A} {g : d.Ω → A} {h : e.Ω → A}

lemma refl (c : Ctx F) (f : c.Ω → A) : c.Dom f c f :=
  ⟨subset_rfl, fun _ _ _ => le_rfl⟩

lemma trans (h₁ : c.Dom f d g) (h₂ : d.Dom g e h) : c.Dom f e h :=
  ⟨h₁.1.trans h₂.1, fun z _ a => (h₁.2 z a).trans (h₂.2 z a)⟩

lemma comp (h : c.Dom f d g) (a : A → B) :
    c.Dom (a ∘ f) d (a ∘ g) := by
  refine ⟨?_, fun z _ b => h.2 z (b ∘ a)⟩
  simpa only [Set.range_comp] using Set.image_mono (f := a) h.1

lemma le_ent [Laws F] (h : c.Dom f d g) : c.ent f ≤ d.ent g := by
  rw [← c.ent_prod_fst c, ← d.ent_prod_fst c]
  exact h.2 c (fun x _ => x)

end Flow.Ctx.Dom

namespace DeskTheory

open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β γ A B : Type}

lemma wt_pos (K : Type) [Field K] [NumberField K] : 0 < wt K := by
  rw [wt]
  exact inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)

namespace Desk

section
variable [Flow.Laws P.flow] (x : Desk P α)

lemma ht_nonneg : 0 ≤ x.ht := Flow.Laws.ht_nonneg x.bundle

lemma H_nonneg (f : α → A) : 0 ≤ x.H f := x.ctx.ent_nonneg f

lemma e_nonneg : 0 ≤ x.e := x.H_nonneg id

lemma H_le_e (f : α → A) : x.H f ≤ x.e := x.ctx.ent_comp_le f id

lemma H_inj {f : α → A} (h : Function.Injective f) : x.H f = x.e :=
  x.ctx.ent_comp_eq h id

lemma H_le (f : α → A) : x.H f ≤ Config.rangeLog f := Flow.Laws.size x.ctx f

lemma e_le : x.e ≤ Real.log (Nat.card α) := by
  simpa [Config.rangeLog] using x.H_le id

end

section
variable [Grading P] (x : Desk P α)

lemma liquid_mono : Monotone x.liquid :=
  fun _ _ h => Grading.liquid x (fun w => (h w).trans Test.fst_le)

lemma ht_le (t : Ticket K α) : x.ht ≤ x.liquid t :=
  x.liquid_mono (show 0 ≤ t from fun _ => Test.nonneg)

lemma liquid_nonneg (t) : 0 ≤ x.liquid t :=
  x.ht_nonneg.trans (x.ht_le t)

end

variable {x : Desk P α} {y : Desk P β} {z : Desk P γ}
         {f : α → A} {g : β → A} {h : γ → A} {F : Frame S} {n : F.M}

lemma Carries.refl (x : Desk P α) (f : α → A) : x.Carries f x f :=
  fun _ => .refl _ _

lemma Carries.trans (h₁ : x.Carries f y g) (h₂ : y.Carries g z h) : x.Carries f z h :=
  fun _ => (h₁ _).trans (h₂ _)

lemma Carries.comp (h : x.Carries f y g) (a : A → B) : x.Carries (a ∘ f) y (a ∘ g) :=
  fun _ => (h _).comp a

lemma Vanish.carry (h : x.Vanish f) (hc : x.Carries f y g) : y.Vanish g :=
  fun v F U i j a => (hc v).zero F U i j.hBd a (h v F U i j a)

lemma Wall.carry (h : x.Wall F n f) (hc : x.Carries f y g) : y.Wall F n g :=
  fun v U i j k a => (hc v).zero F U i j a (h v U i j k a)

lemma Confinement.carry (h : x.Confinement F n f) (hc : x.Carries f y g) :
    y.Confinement F n g :=
  fun v U i j k a => (hc v).zero F U i j.hBd a (h v U i j k a)

lemma Vanish.comp (h : x.Vanish f) (a : A → B) : x.Vanish (a ∘ f) :=
  fun v F U i j b => h v F U i j (b ∘ a)
lemma Wall.comp (h : x.Wall F n f) (a : A → B) : x.Wall F n (a ∘ f) :=
  fun v U i j k b => h v U i j k (b ∘ a)

lemma Confinement.comp (h : x.Confinement F n f) (a : A → B) :
    x.Confinement F n (a ∘ f) :=
  fun v U i j k b => h v U i j k (b ∘ a)

lemma forward (x : Desk P α) [Probing P] (v) : (x.world v).Forward :=
  (Probing.single x v).forward

abbrev packet (x : Desk P α) : Flow.Packet P.flow α where
  desk := x.bundle
  signal := id
  inj := Function.injective_id

end Desk

namespace Merge

variable {c : Ctx P.flow} {x : Desk P c.Ω}

lemma ht (h : Merge c x) : x.ht ≤ c.height := by
  simpa only [Pi.zero_apply, Test.zero_pull, Finset.sum_const_zero]
    using! h.liquid (fun _ => 0)

lemma joint_H (h : Merge c x) (z : Ctx P.flow) (f : c.Ω × z.Ω → A) :
    (x.ctx.prod z).ent f = (c.prod z).ent f := by
  rw [Ctx.ent, Ctx.ent, x.ctx.zero_prod, c.zero_prod]
  exact h.joint z none 0 _ _

lemma dom (h : Merge c x) (f : c.Ω → A) : x.ctx.Dom f c f :=
  ⟨subset_rfl, fun z _ _ => (h.joint_H z _).le⟩

lemma dom' (h : Merge c x) (f : c.Ω → A) : c.Dom f x.ctx f :=
  ⟨subset_rfl, fun z _ _ => (h.joint_H z _).ge⟩

end Merge

namespace Kernel

variable [Grading P] {x k : Desk P α} {f : α → A} {r : ℝ}

lemma liquid (h : Kernel x f k r) (t : Ticket K α) (a : Request P.flow) :
    k.liquid t + r + a.rebate x.ctx f ≤ x.liquid t := by
  have L := h.budget t (fun _ => 0) (fun _ => le_rfl) a
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at L
  refine L.trans (Grading.liquid x (fun w => add_le_add le_rfl ?_))
  exact Test.exact_le.mpr (fun _ _ H => congrArg f (show id _ = _ from H.eq le_rfl))

lemma ht (h : Kernel x f k r) (a : Request P.flow) :
    k.ht + r + a.rebate x.ctx f ≤ x.ht := h.liquid 0 a

lemma liquid' (h : Kernel x f k r) (t : Ticket K α) :
    k.liquid t + r ≤ x.liquid t := by
  simpa [Request.rebate] using h.liquid t ⟨∅,0, by simp⟩

lemma ht' (h : Kernel x f k r) : k.ht + r ≤ x.ht := h.liquid' 0

end Kernel

namespace Block

variable {x : Desk P α} {f : α → A} {r ε : ℝ}

abbrev packet (b : Block x f r ε) : Flow.Packet P.flow (b.I → A) where
  desk := b.y.bundle
  signal a i := (a i).val
  inj := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

lemma ht_div (b : Block x f r ε) :
    b.y.ht / (Fintype.card b.I : ℝ) ≤ r + ε :=
  (div_le_iff₀' (by positivity)).mpr b.ht

def grade [Grading P] (b : Block x f r ε) {k : Desk P α}
    (h : Kernel x f k r) (a : Request P.flow) : Flow.Grade x.bundle f a ε where
  I := b.I
  k := k.packet
  y := b.packet
  k_dom := h.dom
  k_entropy := h.e
  k_trivial := h.trivial
  y_dom := b.dom.comp (fun z i => (z i).val)
  y_entropy := b.e
  budget := by
    change k.ht + b.y.ht / _ + a.rebate x.ctx f ≤ x.ht + ε
    linarith only [b.ht_div, h.ht a]

end Block

instance [Grading P] : Flow.Good P.flow where
  fresh A _ _ := by
    obtain ⟨x,hx,h⟩ := Grading.fresh (P := P) A
    exact ⟨x.packet, Function.surjective_id, h, hx⟩
  pack c _ f := by
    obtain ⟨x,hx⟩ := Grading.merge c
    obtain ⟨y,hy⟩ := Grading.image x f
    exact ⟨⟨y.bundle,Subtype.val,Subtype.val_injective⟩,
      hy.dom.trans (hx.dom f), hy.e.trans (hx.H f), hy.ht.trans hx.ht⟩
  grade d _ f a ε hε := by
    obtain ⟨k,r,h,block⟩ := Grading.reveal d.2 f
    obtain ⟨b⟩ := block ε hε
    exact ⟨b.grade h a⟩

/-- Relabeling on an alphabet equivalence (new-to-old direction). -/
abbrev relabelCtx (x : Desk P α) (e : β ≃ α) : Ctx P.flow :=
  { x.ctx with Ω := β, symbols := e.trans x.ctx.symbols }

namespace Desk

variable [Grading P] (x : Desk P α) (e : β ≃ α)

def relabel : Desk P β :=
  (Grading.merge (relabelCtx x e)).choose

lemma relabel_merge : Merge (relabelCtx x e) (x.relabel e) :=
  (Grading.merge _).choose_spec

lemma carry_relabel : x.Carries id (x.relabel e) e :=
  (x.relabel_merge e).carry ()

lemma liquid_relabel (t : Ticket K α) :
    (x.relabel e).liquid (fun w => (t w).pull e) ≤ x.liquid t := by
  simpa only [Fintype.sum_unique] using! (x.relabel_merge e).liquid (fun _ => t)

lemma ht_relabel : (x.relabel e).ht ≤ x.ht := x.liquid_relabel e 0

lemma H_relabel (f : α → A) : (x.relabel e).H (f ∘ e) = x.H f :=
  ((x.relabel_merge e).H _).trans
    (Flow.Laws.reindex (relabelCtx x e) x.ctx (Equiv.refl _) e
      (fun _ => rfl) (fun _ _ => rfl) none 0 (.exact 1 f))

lemma e_relabel : (x.relabel e).e = x.e :=
  ((x.relabel e).H_inj e.injective).symm.trans (x.H_relabel e id)

lemma relabel_joint (z : Ctx P.flow) (f : α → z.Ω → A) :
    ((x.relabel e).ctx.prod z).ent (fun p => f (e p.1) p.2) =
      (x.ctx.prod z).ent (fun p => f p.1 p.2) := by
  refine ((x.relabel_merge e).joint_H z _).trans ?_
  exact Flow.Laws.reindex ((relabelCtx x e).prod z) (x.ctx.prod z)
    (Equiv.refl _) (e.prodCongr (.refl _)) (fun _ => rfl)
    (by rintro (_|_) _ <;> rfl) none 0 (.exact 1 (fun p => f p.1 p.2))

lemma relabel_dom : (x.relabel e).Dom e x id :=
  ⟨by simp, fun z _ f => (x.relabel_joint e z f).le⟩

lemma dom_relabel : x.Dom id (x.relabel e) e :=
  ⟨by simp, fun z _ f => (x.relabel_joint e z f).ge⟩

end Desk

end DeskTheory
end OAI.NumberTheory.RankCircuits
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Vanish -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Spectrum Set
open scoped Pointwise

/-- Finite interpolation in a function algebra. -/
lemma mem_of_sep {K α : Type*} [Field K] [Finite α] (M : Subalgebra K (α → K))
    (f : α → K) (sep : ∀ a b, f a ≠ f b → ∃ g ∈ M, g a ≠ g b) :
    f ∈ M := by
  classical
  have build (s : Finset α) : ∃ g ∈ M, ∀ a ∈ s, g a = f a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, M.zero_mem, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      by_cases eq : g a = f a
      · exact ⟨g, hg, (Finset.forall_mem_insert ..).mpr ⟨eq, hg'⟩⟩
      have localize (b : s) : ∃ u ∈ M, u a = 1 ∧ u b = 0 := by
        obtain ⟨t, ht, ne⟩ : ∃ t ∈ M, t a ≠ t b := by
          by_cases ef : f a = f b
          · exact ⟨g, hg, by rwa [hg' _ b.property, ← ef]⟩
          exact sep a b ef
        refine ⟨(t a - t b)⁻¹ • (t - algebraMap K _ (t b)),
          M.smul_mem (M.sub_mem ht (M.algebraMap_mem _)) _, ?_, ?_⟩
        · exact inv_mul_cancel₀ (sub_ne_zero.mpr ne)
        · change _ * (t b - t b) = 0
          rw [sub_self, mul_zero]
      choose u hu ua uz using localize
      refine ⟨g + (f a - g a) • ∏ b, u b,
        M.add_mem hg (M.smul_mem (M.prod_mem (fun b _ => hu b)) _),
        (Finset.forall_mem_insert ..).mpr ⟨?_, ?_⟩⟩
      · simp [ua]
      · intro b hb
        have h : (∏ c, u c) b = 0 := by
          rw [Finset.prod_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨b,hb⟩ : s)) (uz _)
        rw [Pi.add_apply, Pi.smul_apply, h, smul_zero, add_zero, hg' _ hb]
  let := Fintype.ofFinite α
  obtain ⟨g, hg, hg'⟩ := build Finset.univ
  rwa [← funext (fun a => hg' a (Finset.mem_univ _))]

namespace DC

variable {S : Scene}

def Negative {E : Type} (U : Set (FloorSpace E)) : Prop :=
  ∃ a, a < 0 ∧ ∀ q ∈ U, q.fst < a

lemma negative_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set (FloorSpace E)} (h : Negative U) {r : ℝ} (hr : 0 < r) : Negative (r • U) := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨_, mul_neg_of_pos_of_neg hr ha,
    by rintro _ ⟨_,hq,rfl⟩; exact mul_lt_mul_of_pos_left (h _ hq) hr⟩

lemma pos_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set (FloorSpace E)} (h : PosBand U) {r : ℝ} (hr : 0 < r) : PosBand (r • U) := by
  obtain ⟨a, b, ha, h⟩ := h
  exact ⟨_, r*b, mul_pos hr ha,
    by
      rintro _ ⟨_,hq,rfl⟩
      exact ⟨mul_lt_mul_of_pos_left (h hq).1 hr, mul_lt_mul_of_pos_left (h hq).2 hr⟩⟩

variable (F : Frame S)

def left (a : ℝ) := half F.H a
def right (a : ℝ) := half (-F.H) (-a)

lemma mem_left (a : ℝ) (q : F.M) : q ∈ left F a ↔ q.fst < a := by
  rw [left, mem_half, F.inner_H]
lemma mem_right (a : ℝ) (q : F.M) : q ∈ right F a ↔ a < q.fst := by
  rw [right, mem_half, inner_neg_left, F.inner_H, neg_lt_neg_iff]

lemma left_cell {a : ℝ} (ha : a ≠ 0) : IsCell (left F a) := isCell_half _ ha
lemma right_cell {a : ℝ} (ha : a ≠ 0) : IsCell (right F a) :=
  isCell_half _ (neg_ne_zero.mpr ha)

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (e : Action S K A)

lemma split {a : ℝ} (ha : a ≠ 0) (x) :
    e.e F (left F a) x + e.e F (right F a) x = x := by
  have c : IsCut univ F.H a := ⟨.univ, F.H_ne_zero, fun _ => ha⟩
  simpa only [left, right, univ_inter, e.univ] using e.cut F c x

def Up (x : A) : Prop := ∀ U, IsCell U → Negative U → e.e F U x = 0

lemma stays {x : A} (hx : Up F e x) {a : ℝ} (ha : a < 0) :
    e.e F (right F a) x = x := by
  have h := split F e ha.ne x
  rwa [hx _ (left_cell F ha.ne) ⟨_, ha, fun _ => (mem_left F a _).mp⟩, zero_add] at h

lemma far_mul {x y : A} {U} (c : IsCell U) {a b d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hu : ∀ q ∈ U, q.fst < d) (hs : d ≤ a + b)
    (hx : e.e F (right F a) x = x) (hy : e.e F (right F b) y = y) :
    e.e F U (x * y) = 0 := by
  refine e.disjoint_range F c (right_cell F hd) (disjoint_left.mpr ?_)
    (e.mul F (right_cell F ha) (right_cell F hb) (right_cell F hd) ?_ hx hy)
  · exact fun _ hq h => (hu _ hq).not_gt ((mem_right F d _).mp h)
  · rintro _ ⟨_,hq,_,hr,rfl⟩
    rw [mem_right] at hq hr ⊢
    exact hs.trans_lt (add_lt_add hq hr)

def ups : Subalgebra K A := {
  carrier := {x | Up F e x}
  , add_mem' hx hy U c h := by rw [map_add, hx U c h, hy U c h, add_zero]
  mul_mem' hx hy U c := by
    rintro ⟨d,hd,h⟩
    have a := div_neg_of_neg_of_pos hd (show (0:ℝ) < 2 from zero_lt_two)
    exact far_mul F e c a.ne a.ne hd.ne h (by rw [add_halves])
      (stays F e hx a) (stays F e hy a)
  algebraMap_mem' k U c := by
    rintro ⟨d,hd,h⟩
    have h0 : 0 ∉ U := fun hg => hd.not_gt (h _ hg)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, e.one_zero F c h0, smul_zero]
}

def Static (x : A) : Prop :=
  Up F e x ∧ ∀ U, IsCell U → PosBand U → e.e F U x = 0

lemma tail {x : A} (hx : Static F e x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    e.e F (right F b) (e.e F (right F a) x) = e.e F (right F a) x := by
  have h := split F e hb.ne' (e.e F (right F a) x)
  have c := (left_cell F hb.ne').inter (right_cell F ha.ne')
  have p : PosBand (left F b ∩ right F a) :=
    ⟨a,b,ha, fun _ ⟨h,g⟩ => ⟨(mem_right F _ _).mp g, (mem_left F _ _).mp h⟩⟩
  rwa [e.inter F (left_cell F hb.ne') (right_cell F ha.ne'), hx.2 _ c p, zero_add] at h

lemma comm {U V} (c : IsCell U) (d : IsCell V) (x : A) :
    e.e F U (e.e F V x) = e.e F V (e.e F U x) := by
  rw [e.inter F c d, e.inter F d c, inter_comm]

lemma static_mul {x y : A} (hx : Static F e x) (hy : Static F e y) :
    Static F e (x*y) := by
  refine ⟨(ups F e).mul_mem hx.1 hy.1, ?_⟩
  rintro U c ⟨a,b,ha,h⟩
  let d := max b 1
  have hd : 0 < d := lt_max_of_lt_right zero_lt_one
  have hu : ∀ q ∈ U, q.fst < d := fun q hq => (h hq).2.trans_le (le_max_left ..)
  have hp := add_pos hd zero_lt_one
  have hn : (-1:ℝ) < 0 := neg_one_lt_zero
  have ht := half_pos ha
  rw [← split F e ht.ne' x, add_mul, map_add]
  rw [far_mul F e c hp.ne' hn.ne hd.ne' hu (by linarith)
    (tail F e hx ht hp) (stays F e hy.1 hn), add_zero]
  rw [← split F e ht.ne' y, mul_add, map_add]
  have l := left_cell F ht.ne'
  have hstay := comm F e (right_cell F hn.ne) l x
  rw [stays F e hx.1 hn] at hstay
  rw [far_mul F e c hn.ne hp.ne' hd.ne' hu (by linarith)
    hstay (tail F e hy ht hp), add_zero]
  refine e.disjoint_range F c (left_cell F ha.ne') (disjoint_left.mpr ?_)
    (e.mul F l l (left_cell F ha.ne') ?_ (e.idempotent F l x) (e.idempotent F l y))
  · exact fun _ hq hh => (h hq).1.not_gt ((mem_left F ..).mp hh)
  · rintro _ ⟨q,hq,r,hr,rfl⟩
    rw [mem_left] at hq hr ⊢
    exact (add_lt_add hq hr).trans_le (add_halves a).le

def statics : Subalgebra K A := {
  carrier := {x | Static F e x}
  , add_mem' hx hy := ⟨(ups F e).add_mem hx.1 hy.1, fun U c h => by
    rw [map_add, hx.2 U c h, hy.2 U c h, add_zero]⟩
  mul_mem' := static_mul F e
  algebraMap_mem' k := ⟨(ups F e).algebraMap_mem k, by
    rintro U c ⟨a,b,ha,h⟩
    have h0 : 0 ∉ U := fun hg => ha.not_gt (h hg).1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, e.one_zero F c h0, smul_zero]⟩
}

end DC

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open Set DeskTheory.Proof
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α β : Type} (w : World S p α)

lemma proj_ghost_dc (F : Frame S) {U} (c : IsCell U) (f) (j : ℤ) :
    W.ghost j (w.proj F U f) =
    w.M.act.e F (((p.val:ℝ)^j) • U) (w.x.val (fun a => W.ghost j (f a))) :=
  (w.M.ghost_e F c _ j).trans (congrArg _ (w.x.ghost_wval f j))

lemma vanishA_int (F : Frame S) {U} (c : IsCell U) (f : α → ℤ)
    (h : w.proj F U (fun a => (f a : Ainf p)) = 0) :
    w.M.act.e F U (w.x.val (fun a => (f a : Cp p))) = 0 := by
  have hh := congrArg (W.ghost 0) h
  rwa [w.proj_ghost_dc F c, zpow_zero, one_smul, map_zero,
    show (fun a => W.ghost 0 (f a : Ainf p)) = (fun a => (f a : Cp p)) from
      funext fun _ => map_intCast ..] at hh

/-- To prove forwardness, it suffices (at finite alphabet) to check the vanishing
of strictly negative projections at the A-level on a separating family. -/
lemma forward_of_sep [Finite α]
    (sep : ∀ (F : Frame S) (a b : α), a ≠ b →
      ∃ g : α → Cp p, DC.Up F w.M.act (w.x.val g) ∧ g a ≠ g b) :
    w.Forward := by
  intro F U c h f
  refine W.ext fun j => ?_
  rw [w.proj_ghost_dc F c, map_zero]
  have r := Model.scale_pos p j
  have hg := mem_of_sep ((DC.ups F w.M.act).comap w.x.val)
    (fun a => W.ghost j (f a))
    (fun a b hn => sep F a b (by rintro rfl; exact hn rfl))
  exact hg _ (c.smul r) (DC.negative_smul h r)

/-- Signal vanishes on positive bands for any payload. -/
def Vanish (f : α → β) : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
    ∀ g : β → Ainf p, w.proj F U (g ∘ f) = 0

/-- A separating family suffices, at A-level. -/
lemma vanish_of_static_sep [Finite α] {f : α → β}
    (sep : ∀ (F : Frame S) (a b : α), f a ≠ f b →
      ∃ g : α → Cp p, DC.Static F w.M.act (w.x.val g) ∧ g a ≠ g b) :
    w.Vanish f := by
  intro F U c h g
  refine W.ext fun j => ?_
  rw [w.proj_ghost_dc F c, map_zero]
  have r := Model.scale_pos p j
  have hg := mem_of_sep ((DC.statics F w.M.act).comap w.x.val)
    (fun a => W.ghost j (g (f a)))
    (fun a b hn => sep F a b (fun eq => hn (congrArg (fun x => W.ghost j (g x)) eq)))
  exact hg.2 _ (c.smul r) (DC.pos_smul h r)

variable {w}

lemma Forward.up_dc [Finite α] (hw : w.Forward) (F : Frame S) (g : α → Cp p) :
    DC.Up F w.M.act (w.x.val g) := by
  classical
  exact mem_of_sep ((DC.ups F w.M.act).comap w.x.val) g fun a b hab =>
    let t (x : α) : ℤ := if g x = g a then 1 else 0
    ⟨fun x => (t x : Cp p),
      fun U c h => w.vanishA_int F c t (hw F U c h _), by simp [t, hab.symm]⟩

lemma Vanish.comp {γ : Type} {f : α → β}
    (h : w.Vanish f) (g : β → γ) : w.Vanish (g ∘ f) :=
  fun F U c p l => h F U c p (l ∘ g)

lemma Vanish.carry {γ : Type} {w' : World S p γ} {f : α → β} {g : γ → β}
    (h : w.Vanish f) (hc : w.Carries f w' g) : w'.Vanish g :=
  fun F U c p l => hc.zero F U c p.hBd l (h F U c p l)

/-- A separating family suffices, at W-level (integer payload tests). -/
lemma vanish_of_sep [Finite α] (hw : w.Forward) {f : α → β}
    (sep : ∀ (F : Frame S) (a b : α), f a ≠ f b → ∃ g : α → ℤ, g a ≠ g b ∧
      ∀ U, IsCell U → PosBand U → w.proj F U (fun i => (g i : Ainf p)) = 0) :
    w.Vanish f := by
  apply vanish_of_static_sep
  intro F a b hab
  obtain ⟨g, ne, h⟩ := sep F a b hab
  exact ⟨fun i => (g i : Cp p),
    ⟨hw.up_dc F _, fun U c p => w.vanishA_int F c g (h U c p)⟩,
    fun e => ne (Int.cast_injective e)⟩

theorem vanish_int_iff [Finite α] (hw : w.Forward) (f : α → ℤ) :
    w.Vanish f ↔ ∀ F U, IsCell U → PosBand U →
      w.proj F U (fun a => (f a : Ainf p)) = 0 :=
  ⟨fun h F U c p => h F U c p Int.cast,
    fun h => vanish_of_sep hw (fun F _ _ ne => ⟨_, ne, h F⟩)⟩

lemma vanish_proj_of_slabs (F : Frame S) {g : α → Ainf p}
    (h : ∀ b, w.proj F (F.slab b) g = 0)
    (G : Frame S) {U} (c : IsCell U) (hp : PosBand U) :
    w.proj G U g = 0 := by
  obtain ⟨a,b,ha,hb⟩ := hp
  let k : Band := ⟨a,max b (a+1),ha,lt_max_of_lt_right (by linarith)⟩
  have sub : U ⊆ G.slab k := fun _ hx => ⟨(hb hx).1, (hb hx).2.trans_le (le_max_left ..)⟩
  have h0 : w.M.wact.e G (G.slab k) (w.x.wval g) = 0 :=
    (w.M.wact.cross_eq (G.slab_tandem F k) _).trans (h k)
  have := congrArg (w.M.wact.e G U) h0
  rw [w.M.wact.inter G c (G.slab_cell k), inter_eq_left.mpr sub, map_zero] at this
  exact this

lemma Vanish.separate {f : α → β} (h : w.Vanish f)
    (F : Frame S) {a b} (ne : f a ≠ f b) :
    ∃ g : α → ℤ, g a ≠ g b ∧
      ∀ U, IsCell U → PosBand U → w.proj F U (fun i => (g i : Ainf p)) = 0 := by
  classical
  let t (x : β) : ℤ := if x = f b then 1 else 0
  exact ⟨t ∘ f, by simp [t, ne], fun U c hp => h F U c hp (fun x => (t x : Ainf p))⟩

lemma Vanish.prod [Finite α] {γ : Type} {f : α → β} {g : α → γ}
    (hf : w.Vanish f) (hg : w.Vanish g) (hw : w.Forward) :
    w.Vanish (fun a => (f a, g a)) :=
  vanish_of_sep hw fun F a b ne => by
    by_cases h : f a = f b
    · exact hg.separate F (fun h' => ne (Prod.ext h h'))
    · exact hf.separate F h

lemma vanish_pi [Finite α] {I : Type} {X : I → Type} (hw : w.Forward) {f : α → ∀ i, X i}
    (h : ∀ i, w.Vanish (fun a => f a i)) : w.Vanish f :=
  vanish_of_sep hw fun F _ _ ne => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact (h i).separate F hi

lemma vanish_const [Finite α] (b : β) : w.Vanish (fun _ => b) :=
  vanish_of_static_sep w fun _ _ _ ne => (ne rfl).elim

private lemma deepZero (k : ℕ) (h : ℝ) :
    W.Deep k h (0 : W p w.M.A) := by
  have e : W.D (0 : W p w.M.A) = 0 := by
    apply W.seq_inj
    rw [W.seq_D, map_zero, W.delta_zero]
  intro m _ j _
  rw [Function.iterate_fixed e, map_zero, norm_zero]
  exact (Real.exp_pos _).le

lemma Vanish.quiet {f : α → β} (h : w.Vanish f) : w.Quiet f := by
  intro l k F U c p
  exact ⟨1, zero_lt_one, by rw [h F U c p l]; exact deepZero (w := w) k 1⟩

end OAI.NumberTheory.RankCircuits.Spectrum.World

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk

open Spectrum

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α A B : Type} {x : Desk P α}

lemma Vanish.world {f : α → A} (h : x.Vanish f) (v : FinPlace K) :
    (x.world v).Vanish f := h v

lemma vanish_const (x : Desk P α) (a : A) : x.Vanish (fun _ => a) :=
  have := x.finite
  fun _ => World.vanish_const _

variable [Probing P]

lemma vanish_int_iff (x : Desk P α) (f : α → ℤ) :
    x.Vanish f ↔ ∀ v F U, IsCell U → PosBand U →
      (x.world v).proj F U (fun a => (f a : Ainf v.1)) = 0 :=
  have := x.finite
  forall_congr' fun v => World.vanish_int_iff (x.forward v) f

lemma Vanish.prod {f : α → A} {g : α → B}
    (hf : x.Vanish f) (hg : x.Vanish g) :
    x.Vanish (fun a => (f a, g a)) :=
  have := x.finite
  fun v => (hf.world v).prod (hg.world v) (x.forward v)

lemma vanish_pi {I : Type} {X : I → Type} {f : α → ∀ i, X i}
    (h : ∀ i, x.Vanish (fun a => f a i)) : x.Vanish f :=
  have := x.finite
  fun v => World.vanish_pi (x.forward v) (fun i => (h i).world v)

variable [Grading P]

/-- World vanishing at even one place forces zero entropy (for this signal). -/
lemma H_zero_of_vanish {f : α → A} (v : FinPlace K)
    (h : (x.world v).Vanish f) : x.H f = 0 := by
  obtain ⟨y, hy⟩ := Grading.image x f
  rw [← hy.e]
  apply Probing.quiet y v
  have := y.nonempty
  obtain ⟨g, hg⟩ :=
    (show Function.Injective ((↑) : Set.range f → A) from Subtype.val_injective).hasLeftInverse
  rw [← hg.id]
  exact ((h.carry (hy.carry v)).comp g).quiet

lemma Vanish.H_zero {f : α → A} (h : x.Vanish f) : x.H f = 0 :=
  H_zero_of_vanish Classical.ofNonempty (h.world _)

end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Lab -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Ports Test Read)
variable {P : Flow.Ports} {v : Flavor K}

/-!
An anchored tape is a multiset of probes (queries) addressed to signals
all available in a configuration at an anchor. A lab prices such pairs of
valid configuration and tape. This file isolates just the structure needed
to obtain an exact flow price. We handle the probe-world semantics separately.
-/

structure Query (P : Flow.Ports) (α : Type) where
  d : ℝ
  l : P.Label
  f : α → P.Val l

abbrev Tape (P : Flow.Ports) (α : Type) := Multiset (Query P α)

namespace Tape

def pull (g : β → α) : Tape P α →+ Tape P β where
  toFun := Multiset.map (fun q => ⟨q.d,q.l,q.f ∘ g⟩)
  map_zero' := rfl
  map_add' _ _ := Multiset.map_add _ _ _

def prod (w : Tape P α) (u : Tape P β) : Tape P (α × β) :=
  pull Prod.fst w + pull Prod.snd u

abbrev read (d : ℝ) (l : P.Label) (f : α → P.Val l) : Tape P α := {⟨d,l,f⟩}

inductive Mix (s : ℝ) : Tape P α → Tape P α → Tape P α → Prop where
  | refl (w) : Mix s w w w
  | add {w₁ w₂ w₃ u₁ u₂ u₃} :
      Mix s w₁ w₂ w₃ → Mix s u₁ u₂ u₃ → Mix s (w₁+u₁) (w₂+u₂) (w₃+u₃)
  | read (d e : ℝ) (l : P.Label) (f : α → P.Val l) :
      Mix s (read d l f) (read e l f) (read ((1-s)*d+s*e) l f)

lemma pull_mem (w : Tape P α) (g : β → α) (q : Query P β) :
    q ∈ pull g w ↔ ∃ t ∈ w, (⟨t.d,t.l,t.f ∘ g⟩ : Query P β) = q :=
  Multiset.mem_map

lemma pull_read (g : β → α) (d l f) :
    pull g (read (P := P) d l f) = read d l (f ∘ g) := rfl

lemma pull_pull {w : Tape P α} (f : β → α) (g : Ω → β) :
    pull g (pull f w) = pull (f ∘ g) w :=
  Multiset.map_map _ _ _

lemma Mix.pull {s} {w₁ w₂ w₃ : Tape P α} (h : Mix s w₁ w₂ w₃) (g : β → α) :
    Mix s (pull g w₁) (pull g w₂) (pull g w₃) := by
  induction h with
  | refl => exact .refl _
  | add _ _ a b => simpa using a.add b
  | read d e l f => exact .read d e l (f ∘ g)

end Tape

structure Legit (h : ℝ) (x : Config S K α) (w : Tape P α) : Prop where
  valid : x.Valid
  held : ∀ q ∈ w, x.Holds (S.core h) q.f

/-- Assign prices to anchored tapes. -/
structure Lab (C : Costs S K) (v : Flavor K) (P : Flow.Ports) where
  cost {α : Type} [Finite α] [Nonempty α] :
    ℝ → Config S K α → Tape P α → ℝ
  base {α : Type} [Finite α] [Nonempty α] (h) {x : Config S K α} (hx : x.Valid) :
    cost h x 0 = C.cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {y : Config S K β} {u} (hy : Legit h y u) :
    cost h (x.prod y) (w.prod u) = cost h x w + cost h y u
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    {h} {x : Config S K α} {w} (hx : Legit h x w) (e : β ≃ α) :
    cost h (Config.pull e x) (Tape.pull e w) = cost h x w
  mono {α : Type} [Finite α] [Nonempty α]
    {h} {x y : Config S K α} {w u} (hx : Legit h x w) (hy : Legit h (x+y) (w+u)) :
    cost h x w ≤ cost h (x+y) (w+u)
  free {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {p : S.Site} {A : Type} {f : α → A} (hp : x.Holds p f) :
    cost h (x + record p f) w = cost h x w
  convex {α : Type} [Finite α] [Nonempty α]
    {h} {x y z : Config S K α} {w u r}
    (hx : Legit h x w) (hy : Legit h y u) (hz : Legit h z r)
    {s : ℝ} (hs : s ∈ Set.Icc 0 1) (mix : Mix s x y z) (tm : Tape.Mix s w u r) :
    cost h z r ≤ (1-s)*cost h x w + s*cost h y u
  anchor {α : Type} [Finite α] [Nonempty α]
    {h k} {x : Config S K α} {w} (hx : Legit h x w) (hy : Legit k x w) :
    cost h x w = cost k x w
  exact {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {d : ℝ} {l : P.Label} {f : α → P.Val l}
    (ha : x.Holds (S.core h) f) (hd : x.Holds (S.core d) f) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  shallow {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {d e : ℝ} {l : P.Label} {f : α → P.Val l}
    (hf : (⟨e,l,f⟩ : Query P α) ∈ w) (hde : d ≤ e) :
    cost h x (w + Tape.read d l f) ≤ cost h x w
  diff {α : Type} [Finite α] [Nonempty α]
    {h} {x : Config S K α} {w} (hx : Legit h x w)
    {d : ℝ} {l : P.Label} {f g : α → P.Val l}
    (hf : (⟨d,l,f⟩ : Query P α) ∈ w) (hg : (⟨d,l,g⟩ : Query P α) ∈ w) :
    cost h x (w + Tape.read d l (f-g)) ≤ cost h x w

namespace Legit
omit [NumberField K]
variable {h : ℝ} {x y : Config S K α} {w u : Tape P α}

lemma add_cfg (a : Legit h x w) (hy : y.Good) : Legit h (x+y) w :=
  ⟨a.valid.add hy, fun q hq => (a.held q hq).add⟩

lemma left (a : Legit h x (w+u)) : Legit h x w :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inl hq))⟩

lemma right (a : Legit h x (w+u)) : Legit h x u :=
  ⟨a.valid, fun q hq => a.held q (Multiset.mem_add.mpr (.inr hq))⟩

end Legit

namespace Lab
variable [Finite α] [Nonempty α] {h : ℝ} {x y : Config S K α} {w u : Tape P α}
  (L : Lab C v P)

lemma mono_cfg (hx : Legit h x w) (hy : y.Good) :
    L.cost h x w ≤ L.cost h (x+y) w := by
  simpa using L.mono hx (y := y) (u := 0) (by simpa using hx.add_cfg hy)

lemma mono_tape (hx : Legit h x (w+u)) : L.cost h x w ≤ L.cost h x (w+u) := by
  simpa using L.mono hx.left (y := 0) (u := u) (by simpa using hx)

lemma chord (h : ℝ) (w : Tape P α) :
    ChordCompatible (fun x => Legit h x w) (fun x => L.cost h x w) where
  valid := Legit.add_cfg
  mono := L.mono_cfg
  free hx hp := L.free hx hp
  convex x y z s m := L.convex x y z s m (.refl _)

lemma same (hx : Legit h x w) (hy : Legit h y w) (m : Match x y) :
    L.cost h x w = L.cost h y w :=
  m.eq_of (L.chord h w) hx hy

end Lab

/-- The empty-probe lab. -/
def simpleLab (C : Costs S K) (v : Flavor K) : Lab C v plain where
  cost _ x _ := C.cost v x
  base _ _ _ := rfl
  prod hx _ _ hy := C.prod v hx.valid hy.valid
  pull hx e := C.pull v hx.valid e
  mono hx hy := C.mono v hx.valid (good_add.mp hy.valid.good).2
  free hx _ _ _ hp := C.free v hx.valid hp
  convex hx hy _ _ hs m _ := C.convex v hx.valid hy.valid hs m
  anchor _ _ := rfl
  exact _ _ _ _ _ _ := le_rfl
  shallow _ _ _ _ _ _ _ := le_rfl
  diff _ _ _ _ _ _ _ := le_rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Session -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

abbrev Exams (S : Scene) (v : FinPlace K) (Ω : Type) :=
  Multiset (ATest S (Cp v.1) Ω)

/-- Spectral session consisting of a configuration with installed probe tests. -/
structure Session (S : Scene) (v : FinPlace K) (Ω : Type) where
  c : Config S K Ω
  ts : Exams S v Ω

theorem Session.ext {x y : Session S v Ω}
    (h1 : x.c = y.c) (h2 : x.ts = y.ts) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Session

variable {x y z : Session S v Ω} {y' : Session S v Ω'} {h : ℝ} {a : Ω → α}

omit [NumberField K] in
/-- Session validity at an exposed port. -/
structure Open (x : Session S v Ω) (h : ℝ) (a : Ω → α) : Prop where
  valid : Spectrum.Valid x.c x.ts
  held : x.c.Holds (S.core h) a

def Sub (x y : Session S v Ω) : Prop :=
  (∃ d, y.c = x.c + d) ∧ (∃ us, y.ts = x.ts + us)

/-- Shift-pullback extension. -/
structure Grows (x : Session S v Ω) (f : Ω' → Ω) (m : ℝ) (y : Session S v Ω') : Prop where
  surj : Function.Surjective f
  cfg : ∃ d, y.c = Config.pull f (Config.shift m x.c) + d
  exams : ∃ us, y.ts = (x.ts.map (ATest.shift m)).map (ATest.pull f) + us

def ask (x : Session S v Ω) (us : Exams S v Ω) : Session S v Ω := ⟨x.c,x.ts + us⟩

def put (x : Session S v Ω) (c : Config S K Ω) : Session S v Ω := ⟨x.c + c,x.ts⟩

abbrev valid (x : Session S v Ω) := Spectrum.Valid x.c x.ts

section
omit [NumberField K]

lemma Open.comp (hx : x.Open h a) (f : α → β) : x.Open h (f ∘ a) :=
  ⟨hx.valid,hx.held.comp f⟩

lemma Open.word (hx : x.Open h a) (u : Word S (Cp v.1) α) :
    (u.map a).All (x.c.Holds (S.core h)) :=
  (Word.all_map ..).mpr (Word.all_of_forall (fun _ => hx.held.comp _) _)

lemma Open.grows {f m} (hx : x.Open h a) (g : x.Grows f m y') (vy : y'.valid) :
    y'.Open (h+m) (a ∘ f) := by
  obtain ⟨d,hc⟩ := g.cfg
  refine ⟨vy,?_⟩
  rw [hc, ← Scene.shift_core]
  exact ((hx.held.shift m).pull f).add

lemma Sub.refl (x : Session S v Ω) : x.Sub x := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

lemma Sub.trans (a : x.Sub y) (b : y.Sub z) : x.Sub z := by
  obtain ⟨⟨d,d'⟩,u,u'⟩ := a
  obtain ⟨⟨e,e'⟩,w,w'⟩ := b
  exact ⟨⟨d+e,by rw [e',d',add_assoc]⟩,u+w,by rw [w',u',add_assoc]⟩

lemma Sub.grows (q : x.Sub y) : x.Grows id 0 y where
  surj := Function.surjective_id
  cfg := by rw [Config.shift_zero,Config.pull_id]; exact q.1
  exams := by
    have : ATest.pull (S := S) (L := Cp v.1) (id : Ω → Ω) = id := by ext t; simp [ATest.pull]
    have eq : ATest.shift (S := S) (L := Cp v.1) (α := Ω) 0 = id := by ext t; simp [ATest.shift]
    rw [this,eq,Multiset.map_id,Multiset.map_id]
    exact q.2

lemma Open.sub (hx : x.Open h a) (q : x.Sub y) (vy : y.valid) : y.Open h a := by
  simpa using hx.grows q.grows vy

lemma ask_sub (x : Session S v Ω) (us) : x.Sub (x.ask us) :=
  ⟨⟨0, by simp [ask]⟩,⟨us,rfl⟩⟩

lemma put_sub (x : Session S v Ω) (d) : x.Sub (x.put d) :=
  ⟨⟨d,rfl⟩,⟨0,by simp [put]⟩⟩

lemma ask_add (x : Session S v Ω) (us rs) :
    x.ask (us+rs) = (x.ask us).ask rs := by simp [ask, add_assoc]

lemma put_add (x : Session S v Ω) (d e) :
    x.put (d+e) = (x.put d).put e := by simp [put, add_assoc]

@[simp] lemma ask_zero (x : Session S v Ω) : x.ask 0 = x := by simp [ask]
@[simp] lemma put_zero (x : Session S v Ω) : x.put 0 = x := by simp [put]

lemma valid_ask (hx : x.valid) {us : Exams S v Ω} (hu : ∀ t ∈ us, t.Held x.c) :
    (x.ask us).valid :=
  ⟨hx.config, fun t ht => (Multiset.mem_add.mp ht).elim (hx.held t) (hu t)⟩

private lemma all_add {p : S.Site} {c d : Config S K Ω} {L : Type} {w : Word S L Ω}
    (h : w.All (c.Holds p)) : w.All ((c+d).Holds p) := by
  induction w with
  | leaf => exact Holds.add h
  | add _ _ i j | mul _ _ i j => exact ⟨i h.1,j h.2⟩
  | cut _ _ _ _ i => exact i h

lemma valid_put (hx : x.valid) {d : Config S K Ω} (hd : d.Good) : (x.put d).valid :=
  ⟨hx.config.add hd, fun t ht => all_add (hx.held t ht)⟩

end

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (R : Arena C v.2)

abbrev cost (x : Session S v Ω) := R.cost x.c x.ts

def signal (x : Session S v Ω) (h : ℝ) (a : Ω → α) : Word S (Cp v.1) α → ℝ :=
  R.N x.c x.ts h ∘ Word.map a

lemma signal_comp (x : Session S v Ω) (h) (a : Ω → α) (f : α → β) (u) :
    x.signal R h a (u.map f) = x.signal R h (f ∘ a) u := by
  rw [signal,signal,Function.comp_apply,Word.map_map]; rfl

lemma Sub.cost (q : x.Sub y) (vx : x.valid) (vy : y.valid) : x.cost R ≤ y.cost R := by
  obtain ⟨⟨d,hc⟩,u,ht⟩ := q
  change Spectrum.Valid .. at vy
  unfold Session.cost
  rw [hc,ht] at vy ⊢
  exact R.mono vx vy

lemma Open.realizable (hx : x.Open h a) : Realizable.{1} (x.signal R h a) :=
  R.model hx.valid hx.held

lemma Open.world (hx : x.Open h a) : ∃ w : World S v.1 α, w.N = x.signal R h a := by
  obtain ⟨M,z,g⟩ := hx.realizable R
  exact ⟨⟨M,z⟩, funext g⟩

lemma Open.grows_signal (hx : x.Open h a) {f m} (g : x.Grows f m y') (vy : y'.valid) (u) :
    y'.signal R (h+m) (a ∘ f) u ≤ x.signal R h a u := by
  obtain ⟨d,hc⟩ := g.cfg
  obtain ⟨us,ht⟩ := g.exams
  unfold signal
  simp only [Function.comp_apply, ← Word.map_map]
  change Spectrum.Valid .. at vy
  rw [hc,ht] at vy ⊢
  exact R.extend hx.valid m g.surj (hx.word u) vy

lemma Open.sub_signal (hx : x.Open h a) (q : x.Sub y) (vy : y.valid) (u) :
    y.signal R h a u ≤ x.signal R h a u := by
  simpa using hx.grows_signal R q.grows vy u

lemma Open.transport (hx : x.Open h a) {k} (hy : x.Open k a)
    (F : Frame S) (U : Set F.M) (hu : IsCell U) (d : ℝ)
    (hd : ∀ q ∈ U, (k-h)*q.fst ≤ d) (u) :
    x.signal R k a (Word.cut F U hu u) ≤ Real.exp d * x.signal R h a (Word.cut F U hu u) :=
  R.transport hx.valid (hx.word u) (hy.word u) F hu d hd


end Session

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Pass -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

section
variable {p : Nat.Primes}

def Pass (N : Word S (Cp p) α → ℝ) (l : WLabel S) (h d : ℝ) (f : α → Ainf p) :=
  ∀ j, l.Ready p j h d → ∀ n < l.k, l.Accepts N f j h d n

lemma accepts_map (N : Word S (Cp p) α → ℝ) (a : α → β) (l : WLabel S)
    (f : β → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ) :
    l.Accepts (N ∘ Word.map a) f j h d n ↔ l.Accepts N (f ∘ a) j h d n := by
  simp only [WLabel.Accepts, WLabel.test, Meets, Function.comp_apply, Word.map, Word.map_map]
  rfl

lemma pass_map (N : Word S (Cp p) α → ℝ) (a : α → β) (l : WLabel S)
    (h d : ℝ) (f : β → Ainf p) :
    Pass (N ∘ Word.map a) l h d f ↔ Pass N l h d (f ∘ a) := by simp only [Pass, accepts_map]

variable {N N' : Word S (Cp p) α → ℝ} {l : WLabel S}
variable {h d : ℝ} {f : α → Ainf p} {j : ℤ} {n : ℕ}

lemma accepts_mono (g : N' ≤ N) (u : l.Accepts N f j h d n) :
    l.Accepts N' f j h d n :=
  fun V s i b e => (g _).trans (u V s i b e)

lemma Pass.mono (u : Pass N l h d f) (g : N' ≤ N) : Pass N' l h d f :=
  fun j r n hn => accepts_mono g (u j r n hn)

lemma pass_lim {ι : Type} {w : ι → Word S (Cp p) α → ℝ}
    {F : Filter ι} [F.NeBot] (lim : Tendsto w F (𝓝 N))
    (ev : ∀ᶠ i in F, Pass (w i) l h d f) :
    Pass N l h d f := by
  intro j r n hn V s i b e
  exact le_of_tendsto (tendsto_pi_nhds.mp lim _) (ev.mono fun _ t => t j r n hn V s i b e)

lemma pass_world [World.Rules S p] (w : World S p α) :
    Pass w.N l h d f ↔ w.Hit l h d f := by
  constructor
  · obtain ⟨j,r⟩ := (l.eventually_ready p h d).exists
    exact fun t => (World.Rules.accepts w l j h d r f).mpr (t j r)
  · exact fun t j r => (World.Rules.accepts w l j h d r f).mp t

end

namespace Session

variable [Finite Ω] [Nonempty Ω] {x y : Session S v Ω} {R : Arena C v.2}
variable {l : WLabel S} {c c' h d : ℝ} {f g : Ω → Ainf v.1} {j : ℤ}

def Has (x : Session S v Ω) (R : Arena C v.2) (c : ℝ) (l : WLabel S)
    (h d : ℝ) (f : Ω → Ainf v.1) : Prop :=
  Pass (R.N x.c x.ts c) l h d f

lemma has_comp {a : Ω → α} {b : α → Ainf v.1} :
    x.Has R c l h d (b ∘ a) ↔ Pass (x.signal R c a) l h d b :=
  (pass_map ..).symm

lemma has_id :
    x.Has R c l h d f ↔ Pass (x.signal R c f) l h d id :=
  has_comp (b := id)

lemma Has.subsession (u : x.Has R c l h d f) (hx : x.Open c f) (q : x.Sub y)
    (vy : y.valid) : y.Has R c l h d f :=
  has_id.mpr ((has_id.mp u).mono (hx.sub_signal R q vy))

variable [World.Rules S v.1]

lemma has_world {a : Ω → α} {w : World S v.1 α} (hw : w.N = x.signal R c a)
    (l : WLabel S) (h d) (b : α → Ainf v.1) :
    x.Has R c l h d (b ∘ a) ↔ w.Hit l h d b := by rw [has_comp, ← hw, pass_world]

lemma has_id_world {w} (hw : World.N w = x.signal R c f) :
    x.Has R c l h d f ↔ w.Hit l h d id :=
  has_world hw l h d id

lemma Open.has_iff (hx : x.Open c f) (r : l.Ready v.1 j h d) :
    x.Has R c l h d f ↔ ∀ n < l.k, l.Accepts (R.N x.c x.ts c) f j h d n := by
  obtain ⟨w,hw⟩ := hx.world R
  rw [has_id_world hw,World.Rules.accepts w l j h d r id,hw,signal]
  simp only [accepts_map, Function.id_comp]

lemma Open.installed (hx : x.Open c f) (r : l.Ready v.1 j h d)
    (inst : l.compile f j c h d ⊆ x.ts) :
    x.Has R c l h d f := by
  rw [hx.has_iff r]
  intro n hn
  have ht : l.test f j c h d n ∈ x.ts :=
    inst ((l.mem_compile ..).mpr ⟨n,hn,rfl⟩)
  exact R.test hx.valid ht

lemma Has.shift (u : x.Has R c l h d f) (hx : x.Open c f) (hy : x.Open c' f) :
    x.Has R c' l h (d-(c'-c)) f := by
  obtain ⟨w,hw⟩ := hx.world R
  obtain ⟨w',hw'⟩ := hy.world R
  rw [has_id_world hw']
  refine World.Rules.shift_hit ?_ ((has_id_world hw).mp u)
  intro F U i _ b e z
  rw [hw,hw']
  exact hx.transport R hy F U i b e z

lemma Has.recenter (u : x.Has R c l h (d-c) f) (hx : x.Open c f) (hy : x.Open c' f) :
    x.Has R c' l h (d-c') f := by
  rw [show d-c'=d-c-(c'-c) by ring]
  exact u.shift hx hy

lemma Open.has_exact (hx : x.Open c f) (hy : x.Open d f) :
    x.Has R c l 0 (d-c) f := by
  refine Has.recenter (c := d) ?_ hy hx
  obtain ⟨w,hw⟩ := hy.world R
  rw [has_id_world hw]
  exact World.Rules.hit_free w l _ _ _ (by simp)

lemma Has.mono (u : x.Has R c l h d f) (hx : x.Open c f) {k : ℕ} {h' d' : ℝ}
    (hk : k ≤ l.k) (le : ∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) :
    x.Has R c {l with k} h' d' f := by
  obtain ⟨w,hw⟩ := hx.world R
  rw [has_id_world hw] at u ⊢
  exact World.Rules.hit_mono u hk le

lemma Has.shallow (u : x.Has R c l h d f) (hx : x.Open c f) {d' : ℝ}
    (le : d' ≤ d) : x.Has R c l h d' f := by
  obtain ⟨_,_,ha,sub⟩ := l.pos
  exact u.mono hx le_rfl (fun _ hq => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left le (ha.trans (sub hq).1).le))

lemma Has.diff (u : x.Has R c l h d f) (t : x.Has R c l h d g)
    (hf : x.Open c f) (hg : x.Open c g) :
    x.Has R c l h d (f-g) := by
  have hx : x.Open c (fun a => (f a, g a)) :=
    ⟨hf.valid, fun _ _ e => Prod.ext (hf.held e) (hg.held e)⟩
  obtain ⟨w,hw⟩ := hx.world R
  exact (has_world hw l h d (Prod.fst-Prod.snd)).mpr
    (((has_world hw l h d Prod.fst).mp u).sub ((has_world hw l h d Prod.snd).mp t))

end Session

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Budget -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}


/-- Weighted sum of hot-cold discrepancies over archimedean places and
the indicated finite places. -/
def flux (P : Flavor K → ℝ) (s : Finset (FinPlace K)) :=
  wt K * ((∑ σ, (P (.arch σ) - P .cold)) + ∑ v ∈ s, (P (.fin v) - P .cold))

lemma weight_nonneg : 0 ≤ wt K := by unfold wt; positivity

lemma flux_add (P Q : Flavor K → ℝ) (s : Finset (FinPlace K)) :
    flux (P+Q) s = flux P s + flux Q s := by
  simp only [flux, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]
  ring

lemma flux_sub_const (P : Flavor K → ℝ) (b : ℝ) (s : Finset (FinPlace K)) :
    flux (fun v => P v - b) s = flux P s := by simp [flux]

lemma tendsto_flux {I : Type*} {l : Filter I} {P : I → Flavor K → ℝ} {Q : Flavor K → ℝ}
    (h : ∀ v, Tendsto (fun i => P i v) l (𝓝 (Q v))) (s : Finset (FinPlace K)) :
    Tendsto (fun i => flux (P i) s) l (𝓝 (flux Q s)) := by
  unfold flux
  exact tendsto_const_nhds.mul
    ((tendsto_finsetSum _ fun _ _ => (h _).sub (h _)).add
      (tendsto_finsetSum _ fun _ _ => (h _).sub (h _)))

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

def profile (x : Reel C Ω α) (T : Config S K α) (v : Flavor K) := x.price v T

/-- PF potential. -/
def pot (x : Reel C Ω α) (T : Config S K α) :=
  ⨅ s, flux (x.profile T) s

/-- Ceiling for credit. -/
def budget (x : Reel C Ω α) :=
  ⨅ T : {T : Config S K α // T.Good}, x.pot T

lemma le_pot {a : ℝ} (h : ∀ s, a ≤ flux (x.profile T) s) : a ≤ x.pot T :=
  le_ciInf h

lemma le_budget {a : ℝ} (h : ∀ T : Config S K α, T.Good → a ≤ x.pot T) : a ≤ x.budget := by
  have : Nonempty {T : Config S K α // T.Good} := ⟨⟨0,good_zero⟩⟩
  exact le_ciInf fun T => h T.1 T.2

lemma pot_congr {U : Config S K β}
    (h : ∀ v, x.price v T = y.price v U) : x.pot T = y.pot U := by
  have : x.profile T = y.profile U := funext h
  unfold pot; rw [this]

namespace Roll
variable (hx : x.Roll)
include hx

lemma flux_nonneg (hT : T.Good) (s) : 0 ≤ flux (x.profile T) s := by
  apply mul_nonneg weight_nonneg
  rw [← neg_le_iff_add_nonneg, ← Finset.sum_neg_distrib]
  simpa only [profile, neg_sub] using hx.pf hT s

lemma flux_bdd (hT : T.Good) : BddBelow (Set.range (flux (x.profile T))) :=
  ⟨0, by rintro _ ⟨s,rfl⟩; exact hx.flux_nonneg hT s⟩

lemma pot_le (hT : T.Good) (s) : x.pot T ≤ flux (x.profile T) s := ciInf_le (hx.flux_bdd hT) s

lemma tendsto_pot (hT : T.Good) : Tendsto (flux (x.profile T)) atTop (𝓝 (x.pot T)) := by
  refine tendsto_atTop_ciInf ?_ (hx.flux_bdd hT)
  intro s t st
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  refine add_le_add le_rfl ?_
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg st
    fun v _ _ => neg_nonneg.mpr (sub_nonpos.mpr (hx.fin_le v hT))

lemma pot_nonneg (hT : T.Good) : 0 ≤ x.pot T := le_pot (hx.flux_nonneg hT)

lemma budget_nonneg : 0 ≤ x.budget := le_budget (fun _ => hx.pot_nonneg)

lemma budget_le (hT : T.Good) : x.budget ≤ x.pot T := by
  unfold budget
  refine ciInf_le (f := fun t : {t : Config S K α // t.Good} => x.pot t) ?_ ⟨T,hT⟩
  exact ⟨0, by rintro _ ⟨⟨_,h⟩,rfl⟩; exact hx.pot_nonneg h⟩

lemma pot_prod (hy : y.Roll) : (x.prod y).pot 0 = x.pot 0 + y.pot 0 := by
  have h : (x.prod y).profile 0 = x.profile 0 + y.profile 0 := funext (hx.base_prod hy)
  have a := (hx.prod hy).tendsto_pot good_zero
  rw [h] at a
  refine tendsto_nhds_unique a ?_
  rw [show flux (x.profile 0 + y.profile 0) = flux (x.profile 0) + flux (y.profile 0)
    from funext (flux_add _ _)]
  exact (hx.tendsto_pot good_zero).add (hy.tendsto_pot good_zero)

end Roll

lemma Iso.budget_le {e E} (i : x.Iso y e E) (hy : y.Roll) : x.budget ≤ y.budget := by
  refine le_budget fun T hT => ?_
  exact ((i.roll hy).budget_le ((good_pull e).mpr hT)).trans
    (pot_congr (fun v => i.price hy v hT)).le

lemma Iso.budget {e E} (i : x.Iso y e E) (hy : y.Roll) : x.budget = y.budget :=
  le_antisymm (i.budget_le hy) (i.symm.budget_le (i.roll hy))

lemma Iso.pot {e E} (i : x.Iso y e E) (hy : y.Roll) : x.pot 0 = y.pot 0 :=
  pot_congr (fun v => by simpa using i.price hy v good_zero)

lemma flux_mono {P Q : Flavor K → ℝ}
    (h : ∀ v, P v - P .cold ≤ Q v - Q .cold) (s) : flux P s ≤ flux Q s :=
  mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun _ _ => h _)
    (Finset.sum_le_sum fun _ _ => h _)) weight_nonneg

lemma Roll.pot_mono (hx : x.Roll) (hT : T.Good) {U : Config S K β}
    (h : ∀ v, x.price v T - x.price .cold T ≤ y.price v U - y.price .cold U) :
    x.pot T ≤ y.pot U :=
  le_pot (fun s => (hx.pot_le hT s).trans (flux_mono h s))

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Capital -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}


/-- Packaged Ready reel. Our desks. -/
structure Station (C : Costs S K) (α : Type) where
  Ω : Type
  [fin : Finite Ω]
  [inh : Nonempty Ω]
  reel : Reel C Ω α
  ready : reel.Ready

instance (x : Station C α) : Finite x.Ω := x.fin
instance (x : Station C α) : Nonempty x.Ω := x.inh

lemma Station.finite (x : Station C α) : Finite α :=
  Finite.of_surjective _ x.ready.onto

lemma Station.nonempty (x : Station C α) : Nonempty α :=
  Nonempty.map x.reel.port inferInstance

abbrev Reel.Ready.box [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} (hx : x.Ready) : Station C α :=
  ⟨Ω, x, hx⟩

/-- Desk with alphabet. -/
structure Bundle (C : Costs S K) where
  α : Type
  st : Station C α

namespace Bundle

def prod (x y : Bundle C) : Bundle C :=
  ⟨_, (x.st.ready.prod y.st.ready).box⟩

instance : Setoid (Bundle C) where
  r x y := ∃ e E, x.st.reel.Iso y.st.reel e E
  iseqv :=
    ⟨fun _ => ⟨_, _, Reel.Iso.refl _⟩,
     by rintro _ _ ⟨_,_,h⟩; exact ⟨_, _, h.symm⟩,
     by rintro _ _ _ ⟨_,_,h⟩ ⟨_,_,g⟩; exact ⟨_, _, h.trans g⟩⟩

end Bundle

def Classes (C : Costs S K) := Quotient (α := Bundle C) inferInstance

namespace Classes

def mk (b : Bundle C) : Classes C := Quotient.mk' b

lemma exists_rep (t : Classes C) : ∃ b, mk b = t := Quotient.exists_rep _

lemma congr {x y : Bundle C} {e E} (i : x.st.reel.Iso y.st.reel e E) :
    mk x = mk y := Quotient.sound ⟨_,_,i⟩

instance : Zero (Classes C) := ⟨mk ⟨_,Reel.ready_unit.box⟩⟩
instance : Add (Classes C) :=
  ⟨Quotient.map₂ Bundle.prod (by
    rintro _ _ ⟨_,_,h⟩ _ _ ⟨_,_,k⟩
    exact ⟨_,_,h.prod k⟩)⟩

lemma zero_eq : (0 : Classes C) = mk ⟨_,Reel.ready_unit.box⟩ := rfl
lemma add_eq (x y : Bundle C) : mk x + mk y = mk (x.prod y) := rfl

lemma comm (a b : Classes C) : a + b = b + a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  obtain ⟨y,rfl⟩ := exists_rep b
  rw [add_eq, add_eq]
  exact congr (Reel.prod_comm_iso x.st.reel y.st.reel)

lemma ident (a : Classes C) : a + 0 = a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  rw [zero_eq, add_eq]
  exact congr (Reel.prod_unit_iso x.st.reel)

instance : AddCommMonoid (Classes C) := {
  zero_add _ := (comm ..).trans (ident _)
  , add_zero := ident
  , add_comm := comm
  , add_assoc a b c := by
    obtain ⟨x,rfl⟩ := exists_rep a
    obtain ⟨y,rfl⟩ := exists_rep b
    obtain ⟨z,rfl⟩ := exists_rep c
    simp only [add_eq]
    exact congr (Reel.prod_assoc_iso x.st.reel y.st.reel z.st.reel)
  nsmul := nsmulRec
}

def budget : Classes C → ℝ :=
  Quotient.lift (fun x : Bundle C => x.st.reel.budget) (by
    rintro x y ⟨_,_,i⟩
    exact i.budget y.st.ready.roll)

lemma budget_nonneg (a : Classes C) : 0 ≤ a.budget := by
  obtain ⟨x,rfl⟩ := exists_rep a
  exact x.st.ready.roll.budget_nonneg

def cap : Classes C → ℝ :=
  (Credit.exists_credit budget_nonneg).choose

lemma credit : Credit (budget (C := C)) cap :=
  (Credit.exists_credit budget_nonneg).choose_spec

end Classes

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

namespace Ready

def cls (hx : x.Ready) : Classes C := Classes.mk ⟨_,hx.box⟩

lemma unit_cls : (ready_unit (C := C)).cls = 0 := rfl
lemma prod_cls (hx : x.Ready) (hy : y.Ready) :
    (hx.prod hy).cls = hx.cls + hy.cls := rfl

lemma iso_cls (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) :
    hx.cls = hy.cls := Classes.congr i

lemma cls_budget (hx : x.Ready) : hx.cls.budget = x.budget := rfl

/-- Height credit. -/
def cap (hx : x.Ready) := hx.cls.cap

lemma cap_nonneg (hx : x.Ready) : 0 ≤ hx.cap := Classes.credit.nonneg _

lemma cap_le (hx : x.Ready) : hx.cap ≤ x.budget :=
  (Classes.credit.le _).trans hx.cls_budget.le

lemma cap_prod (hx : x.Ready) (hy : y.Ready) : hx.cap + hy.cap ≤ (hx.prod hy).cap := by
  unfold cap
  rw [prod_cls]
  exact Classes.credit.add _ _

lemma cap_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) : hx.cap = hy.cap :=
  congrArg Classes.cap (iso_cls hx hy i)

lemma cap_mono (hx : x.Ready) (hy : y.Ready)
    (h : ∀ {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] (z : Reel C Ω₁ γ),
      z.Ready → (x.prod z).budget ≤ (y.prod z).budget) :
    hx.cap ≤ hy.cap := by
  apply Classes.credit.mono
  intro t
  obtain ⟨z,rfl⟩ := Classes.exists_rep t
  change (hx.cls + z.st.ready.cls).budget ≤ (hy.cls + z.st.ready.cls).budget
  rw [← prod_cls, ← prod_cls, cls_budget, cls_budget]
  exact h _ z.st.ready

/-- Height. -/
def ht (hx : x.Ready) := x.pot 0 - hx.cap

lemma ht_nonneg (hx : x.Ready) : 0 ≤ hx.ht :=
  sub_nonneg.mpr (hx.cap_le.trans (hx.roll.budget_le good_zero))

lemma ht_prod (hx : x.Ready) (hy : y.Ready) : (hx.prod hy).ht ≤ hx.ht + hy.ht := by
  unfold ht
  rw [hx.roll.pot_prod hy.roll, ← add_sub_add_comm]
  exact sub_le_sub le_rfl (hx.cap_prod hy)

lemma ht_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) : hx.ht = hy.ht := by
  unfold ht; rw [i.pot hy.roll, cap_iso hx hy i]

lemma tight (hx : x.Ready) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (z : Bundle C), 0 < n ∧
      (n • hx.cls + z.st.ready.cls).budget < n * (hx.cap + ε) + z.st.ready.cap := by
  obtain ⟨n,t,p,h⟩ := Classes.credit.tight hx.cls ε hε
  obtain ⟨z,rfl⟩ := Classes.exists_rep t
  exact ⟨n,z,p,h⟩

end Ready
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Extension -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config S K α}

/-- One desk extends another: joint entropy decreases, budget increases.
Both comparisons allow independent spectators. -/
structure Extension (x : Reel C Ω α) (y : Reel C Ω' β) (f : α → β) : Prop where
  onto : Function.Surjective f
  dom {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : Reel C Ω₁ γ} (hz : z.Ready)
    {A : Type} (g : β × γ → A) :
      (y.prod z).H g ≤ (x.prod z).H (g ∘ Prod.map f id)
  mono {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : Reel C Ω₁ γ} (hz : z.Ready) :
    (x.prod z).budget ≤ (y.prod z).budget

variable {f : α → β}

lemma Extension.trans {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω'']
    {z : Reel C Ω'' γ} {g : β → γ} (h : x.Extension y f) (k : y.Extension z g) :
    x.Extension z (g ∘ f) where
  onto := k.onto.comp h.onto
  dom hz _ r := (k.dom hz r).trans (h.dom hz _)
  mono hz := (h.mono hz).trans (k.mono hz)

lemma Extension.cap (h : x.Extension y f) (hx : x.Ready) (hy : y.Ready) :
    hx.cap ≤ hy.cap := hx.cap_mono hy (fun _ hz => h.mono hz)

lemma Extension.H (h : x.Extension y f) (hx : x.Roll) (hy : y.Roll)
    {A : Type} (g : β → A) : y.H g ≤ x.H (g ∘ f) := by
  rw [← (prod_unit_iso x).H hx (g ∘ f), ← (prod_unit_iso y).H hy g]
  exact h.dom ready_unit _

/-- Trial with independent clocks in a product. -/
def duet (x : Reel C Ω α) (y : Reel C Ω' β) (T : Config S K (α × β)) (s t : Clock) :=
  (x.prod y).test T ((x.shot s).prod (y.shot t))

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma duet_diag (T : Config S K (α × β)) (s) : x.duet y T s s = (x.prod y).trial T s := rfl

lemma Pulse.duet_valid (hx : x.Pulse) (hy : y.Pulse)
    {T : Config S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.duet y T s t).cfg.Valid :=
  ((hx.valid hs).prod (hy.valid ht)).add ((good_pull _).mpr hT)

lemma Roll.price_duet (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : Config S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.prod y).price v T ≤ (x.duet y T s t).bill v :=
  (hx.prod hy).price_quote ((hx.quote hs).prod (hy.quote ht)) v hT

/-- Generic budget comparison by approximating each test's profile
up to additive constants. -/
lemma Roll.budget_le_of (hx : x.Roll) (hy : y.Roll)
    (h : ∀ U : Config S K β, U.Good → ∀ t : Clock, 0 ≤ t →
      ∃ (T : Config S K α) (b : ℝ), T.Good ∧
        ∀ v, y.price v U ≤ x.price v T - b ∧
          x.price v T - b ≤ (y.trial U t).bill v) :
    x.budget ≤ y.budget := by
  refine le_budget fun U hU => le_pot fun s => ?_
  have : Nonempty (Config S K α) := ⟨0⟩
  choose! T b good sand using h U hU
  have tend (v : Flavor K) :
      Tendsto (fun t => x.price v (T t) - b t) horizon (𝓝 (y.price v U)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy.tendsto v hU)
      ((Clock.eventually_ge 0).mono fun t ht => (sand t ht v).1)
      ((Clock.eventually_ge 0).mono fun t ht => (sand t ht v).2)
  apply ge_of_tendsto (tendsto_flux (P := fun t v => x.profile (T t) v - b t) tend s)
  filter_upwards [Clock.eventually_ge 0] with t ht
  rw [flux_sub_const]
  exact (hx.budget_le (good t ht)).trans (hx.pot_le (good t ht) s)

section Scripts


variable {y : Reel C Ω β}

/-- Description of upper shot in terms of lower shot. -/
structure Script (S : Scene) (K : Type) [Field K] (α : Type) where
  A : Config S K α
  fee : ℝ
  depth : ℝ

structure Play (x : Reel C Ω α) (y : Reel C Ω β) (m : Script S K α) (s t : Clock) : Prop where
  cfg : shift m.depth (y.shot t).cfg = (x.shot s).cfg + pull x.port m.A
  q : (y.shot t).q = (x.shot s).q + m.fee

structure OpenScript (x : Reel C Ω α) (y : Reel C Ω β) (m : Script S K α) : Prop where
  good : m.A.Good
  pos : 0 ≤ m.depth
  play {s : Clock} : 0 ≤ s → ∃ t, 0 ≤ t ∧ Play x y m s t

/-- Upper shots are lower shots with scripts played, including a zero script. -/
structure Scripted (x : Reel C Ω α) (y : Reel C Ω β) (f : α → β) : Prop where
  port : y.port = f ∘ x.port
  cover {t : Clock} : 0 ≤ t → ∃ m, OpenScript x y m ∧ ∃ s, 0 ≤ s ∧ Play x y m s t
  zero : ∃ A, OpenScript x y ⟨scale 0 A,0,0⟩

variable {m : Script S K α} {γ : Type} {z : Reel C Ω' γ} {s t : Clock}

def Script.augment (m : Script S K α) (f : α → β) (T : Config S K (β × γ)) :=
  pull Prod.fst m.A + pull (Prod.map f (id (α := γ))) (shift m.depth T)

omit [Finite Ω] [Nonempty Ω] in
lemma OpenScript.good_aug (hm : OpenScript x y m)
    (f : α → β) {T : Config S K (β × γ)} (hT : T.Good) : (m.augment f T).Good := by
  simp [Script.augment, hm.good, hT]


lemma Play.bill (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (ht : 0 ≤ t) (v : Flavor K) {T : Config S K β} (hT : T.Good) :
    (y.trial T t).bill v =
      (x.trial (m.A + pull f (shift m.depth T)) s).bill v - m.fee := by
  unfold Shot.bill
  rw [← C.shift v (hy.trial_valid hT ht) m.depth]
  simp only [trial_cfg, trial_q, map_add, ← pull_shift, p.cfg, port, pull_pull, add_assoc, p.q, sub_add_eq_sub_sub]

lemma OpenScript.price (hm : OpenScript x y m) (port : y.port = f ∘ x.port)
    (hx : x.Roll) (hy : y.Roll) (v : Flavor K) {T : Config S K β} (hT : T.Good) :
    y.price v T ≤ x.price v (m.A + pull f (shift m.depth T)) - m.fee := by
  have g : (m.A + pull f (shift m.depth T)).Good := by simp [hm.good,hT]
  apply ge_of_tendsto ((hx.tendsto v g).sub_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  obtain ⟨t,ht,p⟩ := hm.play hs
  exact (hy.price_le v hT ht).trans (p.bill port hy.toPulse ht v hT).le

variable {T : Config S K (β × γ)}

lemma Play.bill_duet (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (hz : z.Pulse) (ht : 0 ≤ t) {r : Clock} (hr : 0 ≤ r)
    (v : Flavor K) (hT : T.Good) :
    (y.duet z T t r).bill v =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).bill v - m.fee := by
  have cfg : shift m.depth (y.duet z T t r).cfg =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).cfg := by
    simp only [duet, test, Shot.cfg_prod, Config.prod, prod_port, placeAt_port, placeAt_shot,
      Shot.cfg_shift, Script.augment, map_add, ← pull_shift, port, p.cfg, pull_pull]
    rw [add_assoc, add_assoc, add_assoc, add_left_comm (pull _ m.A)]
    rfl
  unfold Shot.bill
  rw [← C.shift v (hy.duet_valid hz hT ht hr) m.depth, cfg]
  simp only [duet, test, Shot.q_prod, placeAt_shot, Shot.q_shift, p.q]
  ring

lemma OpenScript.le_duet (hm : OpenScript x y m) (port : y.port = f ∘ x.port)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Roll) (v : Flavor K) (hT : T.Good) :
    (y.prod z).price v T ≤
      (x.prod (z.placeAt m.depth)).price v (m.augment f T) - m.fee := by
  apply ge_of_tendsto
    (((hx.prod (hz.placeAt _)).tendsto v (hm.good_aug f hT)).sub_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  obtain ⟨t,ht,p⟩ := hm.play hs
  rw [← duet_diag, ← p.bill_duet port hy.toPulse hz.toPulse ht hs v hT]
  exact hy.price_duet hz v hT ht hs

lemma Scripted.budget (h : Scripted x y f)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Ready) :
    (x.prod z).budget ≤ (y.prod z).budget := by
  apply (hx.prod hz.roll).budget_le_of (hy.prod hz.roll)
  intro T hT t ht
  obtain ⟨m,hm,s,hs,p⟩ := h.cover ht
  refine ⟨send m.depth Prod.snd + m.augment f T, m.depth*z.e + m.fee,
    good_send.add (hm.good_aug f hT), fun v => ?_⟩
  rw [hx.move_snd hz hm.pos v (hm.good_aug f hT), sub_add_eq_sub_sub, add_sub_cancel_right]
  refine ⟨hm.le_duet h.port hx hy hz.roll v hT, ?_⟩
  rw [← duet_diag, p.bill_duet h.port hy.toPulse hz.toPulse ht ht v hT]
  exact sub_le_sub
    (hx.price_duet (hz.roll.placeAt _) v (hm.good_aug f hT) hs ht) le_rfl

lemma Scripted.cold (h : Scripted x y f)
    (hx : x.Stock) (hy : y.Stock) (hz : z.Stock) (hT : T.Good) :
    (y.prod z).price .cold T ≤ (x.prod z).price .cold (pull (Prod.map f id) T) := by
  obtain ⟨A,hm⟩ := h.zero
  apply (hm.le_duet h.port hx.roll hy.roll hz.roll .cold hT).trans
  simp only [Script.augment, placeAt_zero, pull_scale, shift_zero, sub_zero]
  rw [add_comm, (hx.prod hz).roll.collapse (hx.prod hz).ported ((good_pull _).mpr hT)]

lemma Scripted.extension (h : Scripted x y f)
    (hx : x.Stock) (hy : y.Stock) : x.Extension y f where
  onto b := by
    obtain ⟨i,hi⟩ := hy.onto b
    rw [h.port] at hi
    exact ⟨_,hi⟩
  dom hz _ g := by
    unfold H
    rw [← pull_send]
    exact h.cold hx hy hz.toStock good_send
  mono hz := h.budget hx.roll hy.roll hz

end Scripts
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Flight -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

lemma cons_nonneg {r : ℝ} {s : Clock} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ cons r s :=
  (parts_nonneg _).mpr ⟨hr,hs⟩

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
variable {T U : Config S K α} {f : α → β}

lemma attach_scripted (x : Reel C Ω α) (hT : T.Good) :
    Scripted x (x.attach T) id := by
  let m (r : ℝ) : Script S K α := ⟨scale r T, r * x.price .cold T, 0⟩
  have p (r s) : Play x (x.attach T) (m r) s (cons r s) := ⟨by simp [m], rfl⟩
  have o (r) (hr : 0 ≤ r) : OpenScript x (x.attach T) (m r) :=
    ⟨hT.scale hr, le_rfl, fun hs => ⟨_, cons_nonneg hr hs, p r _⟩⟩
  refine ⟨rfl, ?_, T, by simpa [m] using o 0 le_rfl⟩
  intro t ht
  obtain ⟨h,g⟩ := (parts_nonneg t).mp ht
  exact ⟨_,o _ h,_,g,by simpa using p t.now t.rest⟩

lemma Stock.attach_ext (hx : x.Stock) (hT : T.Good) :
    Extension x (x.attach T) id :=
  (attach_scripted x hT).extension hx (hx.attach hT)

lemma Stock.residual_ext (hx : x.Stock) (f : α → β) :
    Extension x (x.residual f) id :=
  hx.attach_ext good_send

def itinerary (x : Reel C Ω α) (f : α → β) (T : Config S K α) (a b : ℝ) :
    Script S K α where
  A := scale a (send 1 f) + scale b T
  fee := a * x.H f + b * (x.residual f).price .cold T
  depth := a

lemma flight_play (x : Reel C Ω α) (f : α → β) (T : Config S K α) (a b : ℝ) (s : Clock) :
    Play x (x.flight f T) (x.itinerary f T a b) s (cons b (cons a s)) where
  cfg := by
    rw [flight_shot, Shot.cfg_shift, shift_shift]
    simp [itinerary, residual, add_assoc]
  q := by simp [flight_shot, itinerary, residual, add_assoc, H]

lemma itinerary_open (x : Reel C Ω α) (f : α → β) (hT : T.Good)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpenScript x (x.flight f T) (x.itinerary f T a b) where
  pos := ha
  good := (good_send.scale ha).add (hT.scale hb)
  play hs := ⟨_,cons_nonneg hb (cons_nonneg ha hs), flight_play ..⟩

lemma flight_scripted (x : Reel C Ω α) (f : α → β) (hT : T.Good) :
    Scripted x (x.flight f T) f where
  port := rfl
  zero := ⟨send 1 f + T, by simpa [itinerary] using x.itinerary_open f hT le_rfl le_rfl⟩
  cover {t} ht := by
    obtain ⟨hb,h⟩ := (parts_nonneg _).mp ht
    obtain ⟨ha,hs⟩ := (parts_nonneg _).mp h
    exact ⟨_,x.itinerary_open f hT ha hb,_,hs,
      by simpa using x.flight_play f T t.rest.now t.now t.rest.rest⟩

lemma Stock.flight (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).Ready := (hx.flight_result hf hT).1

lemma Stock.flight_ext (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    Extension x (x.flight f T) f :=
  (flight_scripted x f hT).extension hx (hx.flight hf hT).toStock

lemma Stock.flight_pot (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).pot 0 ≤ (x.residual f).pot T := by
  apply (hx.flight hf hT).roll.pot_mono good_zero
  intro v
  rw [(hx.flight hf hT).roll.cold_zero, sub_zero, hx.flight_base hf hT v]
  exact (hx.residual f).attach_base v hT

lemma Roll.record_free (hx : x.Roll) (v : Flavor K) (hT : T.Good)
    {p : S.Site} (h : ∀ᶠ s in horizon, RD (x.trial T s).cfg p (f ∘ x.port)) :
    x.price v (T + record p f) = x.price v T := by
  apply hx.eq_raw v (hT.add good_record) hT
  filter_upwards [Clock.eventually_ge 0, h] with s hs hd
  have m : Match (x.trial T s).cfg (x.trial (T + record p f) s).cfg := by
    rw [trial_cfg, trial_cfg, map_add, pull_record, ← add_assoc]
    exact hd.cert
  exact m.symm.cost C v (hx.trial_valid (hT.add good_record) hs) (hx.trial_valid hT hs)

lemma Stock.send_zero (hx : x.Stock) (v : Flavor K) (hT : T.Good) (f : α → β) :
    x.price v (send 0 f + T) = x.price v T := by
  rw [add_comm]
  apply hx.roll.record_free v hT
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [Scene.core_zero]
  exact RD.holds ((hx.ported hs).comp f).add

lemma Stock.residual_bound (hx : x.Stock) (v : Flavor K) (f : α → β) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    (x.residual f).price v T ≤ x.price v (send d f + T) - d * x.H f := by
  have h := hx.attach_upper v (good_send (d := 1) (f := f)) hT hd
  rw [scale_send hd, mul_one] at h
  exact h

lemma Stock.residual_price (hx : x.Stock) (v : Flavor K) (f : α → β) (hT : T.Good) :
    (x.residual f).price v T ≤ x.price v T := by
  have h := hx.residual_bound v f hT le_rfl
  rw [hx.send_zero v hT, zero_mul, sub_zero] at h
  exact h

lemma Stock.residual_pot (hx : x.Stock) (f : α → β) :
    (x.residual f).pot 0 ≤ x.pot 0 := by
  apply (hx.residual f).roll.pot_mono good_zero
  intro v
  rw [(hx.residual f).roll.cold_zero, hx.roll.cold_zero, sub_zero, sub_zero]
  exact hx.residual_price v f good_zero

lemma Stock.residual_trivial (hx : x.Stock) (f : α → β) :
    (x.residual f).H f = 0 := by
  refine le_antisymm ?_ ((hx.residual f).roll.H_nonneg _)
  apply (hx.residual_bound .cold f good_send (d := 1) zero_le_one).trans
  rw [one_mul, H, hx.roll.price_match .cold (good_send.add good_send) good_send
    RD.record_self.cert.symm, sub_self]

lemma Ready.residual (hx : x.Ready) (f : α → β) : (x.residual f).Ready :=
  (hx.residual_result f).1

lemma Stock.short_pot (hx : x.Stock) (hf : Function.Surjective f) :
    (x.flight f 0).pot 0 ≤ x.pot 0 :=
  (hx.flight_pot hf good_zero).trans (hx.residual_pot f)

lemma Ready.short_ht (hx : x.Ready) (hf : Function.Surjective f) :
    (hx.flight hf good_zero).ht ≤ hx.ht :=
  sub_le_sub (hx.short_pot hf) ((hx.flight_ext hf good_zero).cap hx _)

/-- Promotion. -/
def promote (x : Reel C Ω α) := x.flight id 0

@[simp] lemma promote_port : x.promote.port = x.port := rfl

lemma Stock.promote (hx : x.Stock) : x.promote.Ready :=
  hx.flight Function.surjective_id good_zero

lemma Stock.promote_e (hx : x.Stock) : x.promote.e = x.e :=
  (hx.flight_result Function.surjective_id good_zero).2

lemma Stock.promote_ext (hx : x.Stock) : x.Extension x.promote id :=
  hx.flight_ext Function.surjective_id good_zero

lemma Stock.promote_bound (hx : x.Stock) (v : Flavor K) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    x.promote.price v T ≤ x.price v (send d id + shift d T) - d * x.e := by
  have h := (itinerary_open x id good_zero hd le_rfl).price (f := id) rfl hx.roll
    (hx.flight Function.surjective_id good_zero).roll v hT
  simp only [itinerary, scale_send hd, mul_one, map_zero, add_zero, pull_id, zero_mul] at h
  exact h

lemma Stock.promote_price (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    x.promote.price v T ≤ x.price v T := by
  have h := hx.promote_bound v hT le_rfl
  rw [shift_zero, hx.send_zero v hT, zero_mul, sub_zero] at h
  exact h

lemma Stock.promote_pot (hx : x.Stock) : x.promote.pot 0 ≤ x.pot 0 :=
  hx.short_pot Function.surjective_id

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_ScanFee -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

section
open MeasureTheory Momentum
open scoped Pointwise

lemma mass_moment_scale (F : Frame S) (U : Set F.M) {t : ℝ} (ht : 0 < t) :
    t * F.mass (t • U) = F.mass U ∧ F.moment (t • U) = F.moment U := by
  have e : MeasurableEmbedding (fun x : F.M => t • x) :=
    (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
  have q : (fun x => t • x) ⁻¹' (t • U) = U :=
    Set.preimage_image_eq U e.injective
  constructor
  · have m := congrArg ENNReal.toReal (e.map_apply (Λ F.M) (t • U))
    rw [q, map_Λ _ ht, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.le] at m
    exact m
  · have m := e.setIntegral_map (μ := Λ F.M) (fun x => x.fst) (t • U)
    rw [q, map_Λ _ ht, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal ht.le] at m
    change t * F.moment (t • U) = ∫ x in U, t * x.fst ∂Λ F.M at m
    rw [integral_const_mul] at m
    exact mul_left_cancel₀ ht.ne' m

end

open scoped Pointwise

def Slack (l : WLabel S) (a b : ℝ) := ∀ q ∈ l.U, 0 ≤ a + q.fst * b
def scanFee (l : WLabel S) (a b : ℝ) := l.F.mass l.U * a + l.F.moment l.U * b

lemma Slack.ready {p : Nat.Primes} {l : WLabel S} {j h d} {a b : ℝ}
    (s : Slack l a b) (r : l.Ready p j h d) : l.Ready p j (h-a) (d-b) := by
  intro q hq
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Model.scale_pos p j).le) (r q hq)
  linarith [s q hq]

namespace Session

variable [Finite Ω] [Nonempty Ω] {x : Session S v Ω} {R : Arena C v.2}
variable {f : Ω → Ainf v.1} {l : WLabel S} {j : ℤ} {c h d : ℝ}

lemma Open.one_test (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {n : ℕ} (hn : n < l.k) :
    (x.ask {l.test f j c h d n}).cost R ≤ x.cost R + scanFee l a b := by
  let t := l.test f j c h d n
  have ht : t.Held x.c := hx.word _
  let z := (v.1.val : ℝ)^j
  have hz : 0 < z := Model.scale_pos _ _
  have fee : t.F.mass t.U * (z*a) + t.F.moment t.U * b = scanFee l a b := by
    obtain ⟨m,w⟩ := mass_moment_scale l.F l.U hz
    unfold scanFee
    rw [← m, ← w, ← mul_assoc, mul_comm _ z]
    rfl
  rw [← fee]
  refine R.add_test hx.valid ht (z*a) b ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩
    change 0 ≤ z*a+b*(z*q.fst)
    linarith only [mul_nonneg hz.le (s q hq)]
  · have e : t.h - z*a = z*(h-a) := (mul_sub ..).symm
    rw [e]
    exact p j (s.ready r) n hn

def first (l : WLabel S) (f : Ω → Ainf v.1) (j : ℤ) (c h d : ℝ) (m : ℕ) :
    Exams S v Ω :=
  WLabel.compile {l with k := m} f j c h d

lemma Open.further (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {m n : ℕ} (hm : m ≤ n) (hn : n ≤ l.k) :
    (x.ask (first l f j c h d n)).cost R ≤
    (x.ask (first l f j c h d m)).cost R + ((n-m:ℕ):ℝ) * scanFee l a b := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    let u := first l f j c h d n
    have e : first l f j c h d (n+1) = u + {l.test f j c h d n} := by
      simp only [u, first, compile_eq, Multiset.range_succ, Multiset.map_add, Multiset.map_singleton,
        ← Multiset.singleton_add]
      exact add_comm ..
    have vld : (x.ask u).valid := valid_ask hx.valid
      (WLabel.compile_held _ _ _ _ _ _ _ hx.held)
    have one := (hx.sub (x.ask_sub _) vld).one_test r s
      (p.subsession hx (x.ask_sub _) vld) (show n < l.k from hn)
    rw [e,ask_add, Nat.succ_sub le, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact one.trans (add_le_add (ih (by omega)) le_rfl)

lemma Open.scan (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f) :
    (x.ask (l.compile f j c h d)).cost R ≤ x.cost R + l.k * scanFee l a b := by
  have t := hx.further r s p (Nat.zero_le l.k) le_rfl
  rw [show first l f j c h d 0 = 0 by simp [first,compile_eq],
    ask_zero, Nat.sub_zero] at t
  exact t

lemma Open.partial_scan (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b a' b' : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {m : ℕ} (hm : m ≤ l.k)
    (s' : Slack l a' b') (p' : x.Has R c {l with k := m} (h-a') (d-b') f) :
    (x.ask (l.compile f j c h d)).cost R ≤
      x.cost R + m * scanFee l a' b' + ((l.k-m:ℕ):ℝ) * scanFee l a b :=
  (hx.further r s p hm le_rfl).trans <| add_le_add
    (hx.scan (l := {l with k := m}) r s' p') le_rfl

lemma Open.scan_free (hx : x.Open c f) (r : l.Ready v.1 j h d)
    (p : x.Has R c l h d f) :
    (x.ask (l.compile f j c h d)).cost R ≤ x.cost R := by
  simpa [scanFee] using hx.scan (R := R) r (a := 0) (b := 0) (by simp [Slack]) (by simpa)

end Session

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Decode -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config
open Flow (Ports Test Read)

variable {P : Flow.Ports} {α β : Type}

lemma test_cases (R : Test P α → Prop)
    (zero : R 0)
    (add : ∀ t u, R t → R u → R (t+u))
    (exact : ∀ (d : ℝ) {A : Type} (f : α → A), R (.exact d f))
    (probe : ∀ d l f, R (.probe d l f)) (t) : R t := by
  induction t using Test.induction with
  | zero => exact zero
  | step r t ih =>
    apply add _ _ _ ih
    rcases r with ⟨d,_|l,f⟩
    · exact exact d f
    · exact probe d l f

lemma test_contains {t : Test P α} {r} (hr : r ∈ t) : ∃ u, t = {r} + u := by
  obtain ⟨u,h⟩ := Multiset.exists_cons_of_mem (show _ ∈ t.reads from hr)
  exact ⟨u,h.trans (Multiset.singleton_add ..).symm⟩

def foldTest {M : Type*} [AddCommMonoid M] (F : Read P α → M) :
    Test P α →+ M where
  toFun t := (t.reads.map F).sum
  map_zero' := rfl
  map_add' t u := by
    rw [show (t+u).reads = t.reads + u.reads from rfl,
      Multiset.map_add, Multiset.sum_add]

lemma fold_single {M : Type*} [AddCommMonoid M] (F : Read P α → M) (r) :
    foldTest F {r} = F r := Multiset.sum_singleton _

/-- Probe queries. -/
def tape : Test P α →+ Tape P α :=
  foldTest fun
    | ⟨_,.exact _,_⟩ => 0
    | ⟨d,.probe l,f⟩ => Tape.read d l f

variable (S : Scene) (K : Type) [Field K]

/-- Exact records. -/
def manifest : Test P α →+ Config S K α :=
  foldTest fun
    | ⟨d,.exact _,f⟩ => send d f
    | ⟨_,.probe _,_⟩ => 0

@[simp] lemma tape_exact (d : ℝ) (f : α → β) : tape (P := P) (.exact d f) = 0 := by
  rw [tape, Test.exact, fold_single]; rfl

@[simp] lemma tape_probe (d l) (f : α → P.Val l) :
    tape (.probe d l f) = Tape.read d l f := by
  rw [tape, Test.probe, fold_single]; rfl

@[simp] lemma manifest_exact (d : ℝ) (f : α → β) :
    manifest S K (P := P) (.exact d f) = send d f := by
  rw [manifest, Test.exact, fold_single]; rfl

@[simp] lemma manifest_probe (d l) (f : α → P.Val l) :
    manifest S K (.probe d l f) = 0 := by
  rw [manifest, Test.probe, fold_single]; rfl

lemma good_manifest (t : Test P α) : (manifest S K t).Good := by
  induction t using test_cases <;> simp [*]

lemma tape_pull (t : Test P α) (f : β → α) :
    tape (t.pull f) = Tape.pull f (tape t) := by
  induction t using test_cases <;> simp [*, Tape.pull_read]

lemma manifest_pull (t : Test P α) (f : β → α) :
    manifest S K (t.pull f) = pull f (manifest S K t) := by
  induction t using test_cases <;> simp [*]

lemma tape_contains {t : Test P α} {d l f} (h : Read.probe d l f ∈ t) :
    (⟨d,l,f⟩ : Query P α) ∈ tape t := by
  obtain ⟨u,e⟩ := test_contains h
  rw [show t = Test.probe d l f + u from e, map_add, tape_probe]
  simp [Tape.read]

lemma manifest_holds {t : Test P α} {d} {f : α → β} (h : Read.exact d f ∈ t) :
    (manifest S K t).Holds (S.core d) f := by
  obtain ⟨u,e⟩ := test_contains h
  rw [show t = Test.exact d f + u from e, map_add, manifest_exact]
  exact holds_record.add

lemma plain_tape (t : Exact α) : tape t = 0 := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma widen_tape (t : Exact α) : tape (P := P) (widen t) = 0 := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma widen_manifest (t : Exact α) :
    manifest S K (P := P) (widen t) = manifest S K t := by
  induction t using test_cases with
  | probe _ l => exact l.elim
  | _ => simp [*]

lemma manifest_scale (t : Test P α) {r : ℝ} (hr : 0 ≤ r) :
    manifest S K (t.retime (r * ·)) = scale r (manifest S K t) := by
  induction t using test_cases with
  | exact =>
    rw [Test.exact_retime, manifest_exact, manifest_exact, scale_send hr]
  | _ => simp [*]

lemma manifest_shift (t : Test P α) (r : ℝ) :
    manifest S K (t.shift r) = shift r (manifest S K t) := by
  induction t using test_cases <;> simp [*]

lemma tape_mix (t : Test P α) (s a b : ℝ) :
    Tape.Mix s (tape (t.shift a)) (tape (t.shift b)) (tape (t.shift ((1-s)*a+s*b))) := by
  induction t using test_cases with
  | probe d l f =>
    simp only [Test.probe_shift,tape_probe]
    rw [show d + ((1-s)*a+s*b) = (1-s)*(d+a)+s*(d+b) by ring]
    exact .read ..
  | add _ _ x y => simpa using x.add y
  | _ => simp [Tape.Mix.refl]

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Haze -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {ι : Type} [Fintype ι]
variable {α : Type} {p : Nat.Primes}

/-- Weak sector confinement on a world. -/
def HazeAt (a : Chart S ι) (K : Sector ι) (w : World S p α) (x : α → ℤ) : Prop :=
  ∀ (U : Set (Space ι)), IsCell U → HBd U →
    (∀ q ∈ closure U, mom ι q ∉ K.cone) →
      w.proj (frame a) U (fun y => x y) = 0

/-- Weak sector confinement. Additive; we don't require closure
under arbitrary functions. Includes the band near zero. -/
def Haze (a : Chart S ι) (K : Sector ι) {F : Type} [Field F] [NumberField F]
    {P : Setup F S} (d : Desk P α) (x : α → ℤ) : Prop :=
  ∀ v, HazeAt a K (d.world v) x

end OAI.NumberTheory.EllipticRank.ANG
end
end
end
