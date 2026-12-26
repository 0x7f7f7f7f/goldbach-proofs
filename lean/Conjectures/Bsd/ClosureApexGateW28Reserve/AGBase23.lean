import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase22

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_EllipticRank_Gems_Token -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems.Catalog

variable {g : Grid} {C : Catalog.{0,0} g}

/-- Typed-tree implementation index. -/
inductive Tag (C : Catalog.{0,0} g)
  | seed (x : C.Key)
  | code (k : Shape.Code g)

abbrev Tag.shape : C.Tag → Shape g
  | .seed x => C.shape x
  | .code k => k.shape

structure Tip (C : Catalog.{0,0} g) where
  n : ℕ
  src : Fin n → C.Tag
  k : Shape.Code g
  i : Shape.Code g
  e : (Shape.pi (fun j => (src j).shape)).Iso (k.shape.prod i.shape)

abbrev Tip.out (t : C.Tip) : Bool → C.Tag
  | false => .code t.k
  | true => .code t.i

inductive Tree (C : Catalog.{0,0} g) : C.Tag → Type
  | leaf (x : C.Key) : Tree C (.seed x)
  | node (t : C.Tip) (arg : ∀ j, Tree C (t.src j)) (b : Bool) : Tree C (t.out b)

/-- A token. Its catalog shape is `Tok.shape`. -/
structure Tok (C : Catalog.{0,0} g) where
  tag : C.Tag
  tree : Tree C tag

abbrev Tok.shape (x : C.Tok) := x.tag.shape

/-- Tokenized catalog. -/
abbrev tokens (C : Catalog.{0,0} g) : Catalog.{0,0} g where
  Key := C.Tok
  shape := Tok.shape
  Aux := C.Aux
  auxSym := C.auxSym

/-- Primitive token. -/
abbrev Tok.seed (x : C.Key) : C.Tok := ⟨.seed x, .leaf x⟩

@[simp] theorem Tok.shape_seed (x : C.Key) : (seed x).shape = C.shape x := rfl

/-- Token inclusion. -/
def offer (C : Catalog.{0,0} g) : Rename C.Sym C.tokens.Sym where
  slot
    | .key x => .key (.seed x)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

/-- Split data. -/
structure Fork (C : Catalog.{0,0} g) where
  n : ℕ
  arg : Fin n → C.Tok
  K : Shape.Code g
  I : Shape.Code g
  e : ((SlotList.ofFamily arg).bundle C.tokens).Iso (K.shape.prod I.shape)

namespace Fork

abbrev src (f : C.Fork) : SlotList C.Tok := .ofFamily f.arg

abbrev shape (f : C.Fork) := f.src.bundle C.tokens

abbrev ctx (f : C.Fork) := f.src.lot C.tokens

abbrev tip (f : C.Fork) : C.Tip :=
  ⟨f.n, fun j => (f.arg j).tag, f.K, f.I, f.e⟩

/-- Both results. `false`: kernel. `true`: image. -/
abbrev child (f : C.Fork) (b : Bool) : C.Tok :=
  ⟨_, .node f.tip (fun j => (f.arg j).tree) b⟩

abbrev k (f : C.Fork) := f.child false
abbrev i (f : C.Fork) := f.child true

@[simp] theorem shape_k (f : C.Fork) : f.k.shape = f.K.shape := rfl
@[simp] theorem shape_i (f : C.Fork) : f.i.shape = f.I.shape := rfl

theorem vol (f : C.Fork) : f.shape.vol = f.k.shape.vol + f.i.shape.vol := by
  rw [Shape.vol_eq_of_iso f.e, Shape.vol_prod]

theorem vol_child_le (f : C.Fork) (b) : (f.child b).shape.vol ≤ f.shape.vol := by
  rw [vol]
  cases b with
  | false => exact le_add_of_nonneg_right (Shape.vol_nonneg _)
  | true => exact le_add_of_nonneg_left (Shape.vol_nonneg _)

/-- Projection to image shape. -/
def proj (f : C.Fork) : f.shape.Hom f.i.shape :=
  (LinearMap.snd _ _ _).comp f.e.toLinearMap

/-- Inclusion from kernel shape. -/
def inc (f : C.Fork) : f.k.shape.Hom f.shape :=
  f.e.symm.toLinearMap.comp (LinearMap.inl _ _ _)

end Fork

namespace Tok

def view : C.Tok → C.Key ⊕ (C.Fork × Bool)
  | ⟨_, .leaf x⟩ => .inl x
  | ⟨_, .node t arg b⟩ =>
    .inr (⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩, b)

@[simp] theorem view_seed (x : C.Key) : (seed x).view = Sum.inl x := rfl
@[simp] theorem view_child (f : C.Fork) (b) : (f.child b).view = Sum.inr (f, b) := rfl

def unroll : C.Tok ≃ C.Key ⊕ (C.Fork × Bool) where
  toFun := view
  invFun := Sum.elim seed (fun p => p.1.child p.2)
  left_inv
    | ⟨_, .leaf _⟩ | ⟨_, .node ..⟩ => rfl
  right_inv
    | .inl _ | .inr _ => rfl


theorem induction {motive : C.Tok → Prop}
    (seed : ∀ x : C.Key, motive (.seed x))
    (child : ∀ (f : C.Fork) (b : Bool), (∀ j, motive (f.arg j)) → motive (f.child b))
    (x : C.Tok) : motive x := by
  obtain ⟨_, t⟩ := x
  induction t with
  | leaf x => exact seed x
  | node t arg b ih =>
    exact child ⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩ b ih
end Tok

namespace Tok

/-- Evaluate tokens recursively. Reduction on both forms by rfl. -/
def fold {β : Sort*} (x₀ : C.Key → β)
    (child : (f : C.Fork) → Bool → (Fin f.n → β) → β) (x : C.Tok) : β :=
  Tree.rec (motive := fun _ _ => β) x₀
    (fun t arg => child ⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩) x.tree

def depth : C.Tok → ℕ := fold (fun _ => 0) (fun _ _ d => Finset.univ.sup d + 1)

/-- Size bound (arity, volume) at every node, no depth bound here. -/
def Fits (m : ℕ) : C.Tok → Prop :=
  fold (fun x => (C.shape x).vol ≤ m)
    (fun f _ r => f.n ≤ m ∧ f.shape.vol ≤ m ∧ ∀ j, r j)

@[simp] theorem depth_seed (x : C.Key) : (seed x).depth = 0 := rfl
@[simp] theorem fits_seed (m : ℕ) (x : C.Key) :
    (seed x).Fits m ↔ (C.shape x).vol ≤ m := .rfl

end Tok

namespace Fork

def depth (f : C.Fork) := Finset.univ.sup (fun j => (f.arg j).depth) + 1

def Fits (m : ℕ) (f : C.Fork) : Prop :=
  f.n ≤ m ∧ f.shape.vol ≤ m ∧ ∀ j, (f.arg j).Fits m

@[simp] theorem depth_child (f : C.Fork) (b) : (f.child b).depth = f.depth := rfl

@[simp] theorem fits_child (m) (f : C.Fork) (b) : (f.child b).Fits m ↔ f.Fits m := .rfl

theorem arg_lt (f : C.Fork) (j) : (f.arg j).depth < f.depth :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (f.arg j).depth) (Finset.mem_univ j))

end Fork

theorem Tok.Fits.vol {m} {x : C.Tok} (h : x.Fits m) : x.shape.vol ≤ m := by
  induction x using Tok.induction with
  | seed => exact h
  | child f b =>
    rw [Fork.fits_child] at h
    exact (f.vol_child_le b).trans h.2.1

end OAI.NumberTheory.EllipticRank.Gems.Catalog
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_RenameChart -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Relabeling charts and their price systems. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

variable {A : Type} {c d : E.Chart} {s : Set E.Root} {a : E.Key}

namespace Perm

variable (π : E.Perm)

def chart (c : E.Chart) : E.Chart := c.map π.spot.toEmbedding

@[simp] lemma mem_chart {p} : π.spot p ∈ π.chart c ↔ p ∈ c :=
  Finset.mem_map' π.spot.toEmbedding

@[simp] lemma key_mem {a} : Spot.key (π.key a) ∈ π.chart c ↔ Spot.key a ∈ c :=
  π.mem_chart (p := .key _)

lemma chart_mul (ρ : E.Perm) (c : E.Chart) :
    (π * ρ).chart c = π.chart (ρ.chart c) := by
  ext p
  obtain ⟨p,rfl⟩ := (π * ρ).spot.surjective p
  rw [mem_chart, spot_mul, mem_chart, mem_chart]

@[simp] lemma chart_one (c) : (1 : E.Perm).chart c = c := by
  ext p
  simpa [spot_one] using (1 : E.Perm).mem_chart (c := c) (p := p)

@[simp] lemma inv_chart_chart (c) : (π⁻¹).chart (π.chart c) = c := by
  rw [← chart_mul, inv_mul_cancel, chart_one]

@[simp] lemma chart_inv_chart (c) : π.chart ((π⁻¹).chart c) = c := by
  rw [← chart_mul, mul_inv_cancel, chart_one]

lemma chart_surjective : Function.Surjective π.chart :=
  fun c => ⟨_,π.chart_inv_chart c⟩

lemma chart_mono (h : c ⊆ d) : π.chart c ⊆ π.chart d := by
  intro p m
  obtain ⟨p,rfl⟩ := π.spot.surjective p
  exact π.mem_chart.mpr (h (π.mem_chart.mp m))

def rename (c : E.Chart) : c.ctx.Rename (π.chart c).ctx where
  key := Equiv.subtypeEquiv π.spot (fun _ => π.mem_chart.symm)
  agrees i := (π.spot_bundle i.val).symm

lemma act_emb (c : E.Chart) :
    π.act ∘ (π.chart c).emb = c.emb ∘ (π.rename c).send.symm := by
  funext x p
  change p.sym (π.act _) = p.sym (c.emb _)
  rw [π.act_at]
  by_cases m : p ∈ c
  · rw [c.emb_at m, Chart.emb_at (π.mem_chart.mpr m)]
    exact ((π.rename c).symm_apply ⟨p,m⟩ x).symm
  · simp only [Spot.sym, Chart.emb, π.mem_chart, m, dite_false]
    cases p <;> rfl

lemma Q_chart (c : E.Chart) (v : E.Mode) (u : ℝ) (T : Test (E.port v) E.Ω) :
    (π.chart c).ctx.Q v (fun _ => u) ((T.pull π.act).pull (π.chart c).emb) =
      c.ctx.Q v (fun _ => u) (T.pull c.emb) := by
  rw [Test.pull_pull, π.act_emb, ← Test.pull_pull]
  exact (π.rename c).reindex_symm ..

lemma uses (f : E.Ω → A) (h : Uses c f) : Uses (π.chart c) (f ∘ π.act) :=
  fun _ _ g => h fun p m => by
    rw [π.act_at, π.act_at, g _ (π.mem_chart.mpr m)]

lemma uses_iff {f : E.Ω → A} : Uses (π.chart c) (f ∘ π.act) ↔ Uses c f := by
  refine ⟨fun h => ?_, π.uses f⟩
  have j := (π⁻¹).uses _ h
  rwa [inv_chart_chart, Function.comp_assoc, act_inv_act, Function.comp_id] at j

end Perm

lemma Key.Legal.perm (π : E.Perm) (h : a.Legal) : (π.key a).Legal where
  nonconst := by
    obtain ⟨x,y,t⟩ := h.nonconst
    obtain ⟨x,rfl⟩ := π.act_surjective x
    obtain ⟨y,rfl⟩ := π.act_surjective y
    exact ⟨x,y,by rw [← π.arg]; exact t⟩
  height := h.height
  capacity c := by
    obtain ⟨c,rfl⟩ := π.chart_surjective c
    rw [← π.arg, π.uses_iff, π.key_mem, ← π.res]
    intro u m
    exact (π.Q_chart c none 0 (.exact 1 a.res)).le.trans (h.capacity _ u m)
  recover c := by
    obtain ⟨c,rfl⟩ := π.chart_surjective c
    rw [← π.arg, π.uses_iff, π.key_mem, ← π.res, ← π.pad]
    intro sc m v u d T
    rw [← (π.rename c).reindex, ← (π.rename c).reindex (t := T + _ + _)]
    have back : π.act ∘ ((π.chart c).emb ∘ (π.rename c).send) = c.emb := by
      rw [← Function.comp_assoc, π.act_emb, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
    simp only [Test.add_pull, Test.exact_pull, Function.comp_assoc, back]
    exact h.recover c sc m v u d _

lemma Perm.key_surjective (π : E.Perm) : Function.Surjective π.key :=
  fun a => ⟨(π⁻¹).key a, by rw [← Perm.key_mul, mul_inv_cancel, Perm.key_one]⟩

lemma Chart.Sound.perm (h : c.Sound) (π : E.Perm) : (π.chart c).Sound := by
  intro a
  obtain ⟨a,rfl⟩ := π.key_surjective a
  rw [π.key_mem, ← π.arg, π.uses_iff]
  intro m
  exact ⟨(h a m).1.perm _, (h a m).2⟩

lemma Chart.Within.perm (h : c.Within s) (π : E.Perm) :
    (π.chart c).Within (π.root '' s) := by
  intro r m
  obtain ⟨r,rfl⟩ := π.root.surjective r
  exact ⟨r,h r (π.mem_chart.mp m),rfl⟩

lemma On.perm {f : E.Ω → A} (h : On s f) (π : E.Perm) :
    On (π.root '' s) (f ∘ π.act) := by
  obtain ⟨c,g,w,u⟩ := h
  exact ⟨_,g.perm _,w.perm _,π.uses _ u⟩

lemma Based.perm {P : Flow.Ports} {T : Test P E.Ω} (h : Based s T) (π : E.Perm) :
    Based (π.root '' s) (T.pull π.act) := by
  intro r m
  obtain ⟨_,t,rfl⟩ := Test.mem_pull.mp m
  exact (h _ t).perm _

lemma Perm.tendsto_chart (π : E.Perm) : Tendsto π.chart E.charts E.charts := by
  let C := {c : E.Chart // c.Sound}
  let F (c : C) : C := ⟨_,c.2.perm π⟩
  have h : Tendsto F atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    exact (eventually_ge_atTop (⟨_,c.2.perm π⁻¹⟩ : C)).mono fun d l => by
      show c.val ⊆ π.chart _
      rw [← π.chart_inv_chart c.val]
      exact π.chart_mono l
  exact tendsto_map'_iff.mpr (tendsto_map.comp h)

lemma Perm.eventually_chart (π : E.Perm) {P : E.Chart → Prop} :
    (∀ᶠ c in E.charts, P (π.chart c)) ↔ (∀ᶠ c in E.charts, P c) :=
  ⟨fun h => ((π⁻¹).tendsto_chart.eventually h).mono fun _ t => by simpa using t,
   π.tendsto_chart.eventually⟩

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Join -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Disjoint union price formula. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Chart
variable [DecidableEq E.Spot]
variable {c d : E.Chart} (g : Disjoint c d)
include g

def sumUnion : c ⊕ d ≃ (↑(c ∪ d : E.Chart) : Type) :=
  let f : c ⊕ d → ↥(c ∪ d : E.Chart) := Sum.elim
    (fun p => ⟨p.val,Finset.mem_union_left _ p.2⟩)
    (fun p => ⟨p.val,Finset.mem_union_right _ p.2⟩)
  Equiv.ofBijective f (by
    refine ⟨?_, ?_⟩
    · rintro (⟨p,h⟩|⟨p,h⟩) (⟨q,k⟩|⟨q,k⟩) e
      all_goals obtain rfl : p = q := congrArg Subtype.val e
      · rfl
      · exact (Finset.disjoint_left.mp g h k).elim
      · exact (Finset.disjoint_left.mp g k h).elim
      · rfl
    · rintro ⟨p,h⟩
      rcases Finset.mem_union.mp h with l|r
      · exact ⟨.inl ⟨p,l⟩,rfl⟩
      · exact ⟨.inr ⟨p,r⟩,rfl⟩)

def join : (c.ctx.prod d.ctx).Rename (ctx (c ∪ d)) where
  key := sumUnion g
  agrees := by rintro (_|_) <;> rfl

lemma join_fst : c.read ∘ (emb (c ∪ d) ∘ (join g).send) = Prod.fst := by
  funext x p
  change p.val.sym (emb _ _) = _
  rw [emb_at (Finset.mem_union_left _ p.2)]
  exact ((join g).apply (Sum.inl p) x).symm

lemma pull_join_fst {P} {T : Test P E.Ω} (h : Scoped c T) :
    (T.pull (emb (c ∪ d))).pull (join g).send = (T.pull c.emb).pull Prod.fst := by
  rw [← join_fst g, ← Test.pull_pull (T.pull c.emb), h.emb, Test.pull_pull]

lemma join_snd : d.read ∘ (emb (c ∪ d) ∘ (join g).send) = Prod.snd := by
  funext x p
  change p.val.sym (emb _ _) = _
  rw [emb_at (Finset.mem_union_right _ p.2)]
  exact ((join g).apply (Sum.inr p) x).symm

lemma pull_join_snd {P} {T : Test P E.Ω} (h : Scoped d T) :
    (T.pull (emb (c ∪ d))).pull (join g).send = (T.pull d.emb).pull Prod.snd := by
  rw [← join_snd g, ← Test.pull_pull (T.pull d.emb), h.emb, Test.pull_pull]

lemma starts_join (s : E.Spot → ℝ) :
    (fun i => s i.val) ∘ (join g).key =
    Sum.elim (fun i : c.ctx.I => s i.val) (fun j : d.ctx.I => s j.val) := by
  funext i
  cases i <;> rfl

lemma union_atQ (v : E.Mode) (s)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    atQ (c ∪ d) v s (X + Y) = c.atQ v s X + d.atQ v s Y := by
  unfold atQ
  rw [← (join g).reindex, starts_join g (fun p => E.D * s p),
    Test.add_dil, Test.add_pull, Test.add_pull, pull_join_fst g (Scoped.dil_iff.mpr h),
    pull_join_snd g (Scoped.dil_iff.mpr j), Kit.prod_add, add_div]

lemma union_q (v : E.Mode) (u)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    q (c ∪ d) v u (X + Y) = c.q v u X + d.q v u Y :=
  union_atQ g v (fun _ => u) h j

omit g

lemma insert_q (v : E.Mode) {u} {p} (m : p ∉ c) {T : Test (E.port v) E.Ω}
    (h : Scoped c T) {b} (hu : u ≤ b) :
    q (insert p c) v u (T + .exact b p.sym) = c.q v u T + (b-u)*p.e := by
  rw [← Finset.union_singleton, union_q (by simpa) _ _ h
    (Scoped.exact_iff.mpr (Uses.spot (by simp))), single_price _ _ _ hu]

end Chart

lemma Chart.q_sub (v : E.Mode) (u) {c d : E.Chart} (l : c ⊆ d)
    {T : Test (E.port v) E.Ω} (h : Scoped c T) :
    d.q v u T = c.q v u T := by
  classical
  have g : Disjoint c (d \ c) := Finset.disjoint_sdiff
  simpa [Finset.union_sdiff_of_subset l] using union_q g v u h Scoped.zero

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Neutral -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Neutrality under adding sound splits. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Chart
variable {c d : E.Chart} {v : E.Mode} {u w z : ℝ} {A : Type}

lemma Sound.lead (g : c.Sound) (w z) : Scoped c (c.lead w z) := by
  refine Scoped.sum_iff.mpr ?_
  rintro (r|a) m
  · exact Scoped.exact_iff.mpr (.root m)
  · exact Scoped.exact_iff.mpr ((g _ m).2.res m)

lemma union_inc [DecidableEq E.Spot] (g : Disjoint c d)
    (l : c.Sound) (r : d.Sound) (v : E.Mode) (w z)
    {X Y : Test (E.port v) E.Ω} (h : Scoped c X) (j : Scoped d Y) :
    inc (c ∪ d) v w z (X + Y) = c.inc v w z X + d.inc v w z Y := by
  unfold inc lead tax
  rw [Finset.sum_union g, Finset.sum_union g, map_add, add_add_add_comm,
    ← lead, ← lead,
    union_q g _ _ ((Scoped.widen_iff.mpr (l.lead w z)).add h)
      ((Scoped.widen_iff.mpr (r.lead w z)).add j), add_sub_add_comm]

lemma part {p} (m : p ∈ c) (w z) : p.lead w z ≤ c.lead w z :=
  Test.le_sum m

/-- Free tap atop base bill, with other reads present. -/
def Gift (c : E.Chart) (v : E.Mode) (u : ℝ) (B X : Test (E.port v) E.Ω) :=
  ∀ T, B ≤ T → c.q v u (T + X) ≤ c.q v u T

namespace Gift
variable {B X Y : Test (E.port v) E.Ω}

lemma le (h : X ≤ B) : c.Gift v u B X :=
  fun _ t => c.mono _ _ (Test.add_le.mpr ⟨le_rfl,h.trans t⟩)

lemma up (h : c.Gift v u B X) (l : B ≤ Y) : c.Gift v u Y X :=
  fun _ t => h _ (l.trans t)

lemma down (h : c.Gift v u B X) (l : Y ≤ X) : c.Gift v u B Y :=
  fun _ t => (c.mono _ _ (add_le_add le_rfl l)).trans (h _ t)

lemma bind (h : c.Gift v u B X) (j : c.Gift v u (B+X) Y) : c.Gift v u B Y :=
  fun _ t => (c.mono _ _ (add_le_add Test.fst_le le_rfl)).trans
    ((j _ (add_le_add t le_rfl)).trans (h _ t))

lemma add (h : c.Gift v u B X) (j : c.Gift v u B Y) : c.Gift v u B (X+Y) := by
  intro T t
  rw [← add_assoc]
  exact (j _ (t.trans Test.fst_le)).trans (h _ t)

lemma sum {ι : Type*} {s : Finset ι} {X : ι → Test (E.port v) E.Ω}
    (h : ∀ i ∈ s, c.Gift v u B (X i)) :
    c.Gift v u B (∑ i ∈ s, X i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (le Test.nonneg) h

lemma uses {f : E.Ω → A} {b} (h : Uses d f)
    (k : ∀ p ∈ d, c.Gift v u B (.exact b p.sym)) :
    c.Gift v u B (.exact b f) :=
  (sum k).down (Test.exact_le.mpr fun _ _ j => h fun _ m => j.eq (Test.le_sum (T := fun p => Test.exact b p.sym) m))

lemma pad (g : c.Sound) {a} (m : Spot.key a ∈ c) {b}
    (arg : c.Gift v u B (.exact b a.arg))
    (res : c.Gift v u B (.exact b a.res)) : c.Gift v u B (.exact b a.pad) := by
  intro T t
  have h : c.q v u (T + .exact b a.arg + .exact b a.res + .exact b a.pad) ≤
      c.q v u (T + .exact b a.arg + .exact b a.res) := by
    unfold q
    simp only [Test.add_dil, Test.exact_dil, Test.add_pull, Test.exact_pull]
    exact div_le_div_of_nonneg_right
      ((g _ m).1.recover c (g _ m).2 m v _ _ _) E.Z_pos.le
  exact (c.mono _ _ (add_le_add (Test.fst_le.trans Test.fst_le) le_rfl)).trans
    (h.trans ((res _ (t.trans Test.fst_le)).trans (arg _ t)))

/-- At floor level, symbols of subchart readable from its leads. -/
lemma floorSpot (g : c.Sound) (gd : d.Sound) (sub : d ⊆ c) (hz : -w ≤ z)
    (v : E.Mode) (u) (p) (m : p ∈ d) :
    c.Gift v u (widen (d.lead w z)) (.exact (-w) p.sym) := by

  induction p using (measure (Spot.level (E := E))).wf.induction with
  | h p ih =>
    cases p with
    | root r => exact le (Test.widen_mono (part m w z))
    | key a =>
      change Gift _ _ _ _ (.exact _ a.pad)
      apply pad g (sub m) _ (le ((Test.exact_mono hz).trans (Test.widen_mono (part m w z))))
      let d' := d.filter fun p => p.level ≤ a.n
      have arg : Uses d' a.arg :=
        (gd _ m).2.level fun _ t l => Finset.mem_filter.mpr ⟨t,l⟩
      refine uses arg fun p m' => ?_
      obtain ⟨t,l⟩ := Finset.mem_filter.mp m'
      exact ih p (Nat.lt_succ_of_le l) t

end Gift

section
variable [DecidableEq E.Spot]

lemma insert_q_lead {p} (m : p ∉ c)
    (g : c.Sound) (g' : Sound (insert p c))
    (hw : 0 < w) (hz : -w ≤ z) (v : E.Mode)
    {T : Test (E.port v) E.Ω} (h : Scoped c T)
    (l : widen (c.lead w z) ≤ T) :
    q (insert p c) v (-(2*w)) (T + widen (p.lead w z)) =
      c.q v (-(2*w)) T + p.tax w z := by
  have lo : -(2*w) < -w := by linarith only [hw]
  have j := insert_q v m h lo.le
  cases p with
  | root r =>
    rw [show -w - -(2*w) = w by ring] at j
    exact j
  | key a =>
    let d : E.Chart := insert (.key a) c
    have m' : Spot.key a ∈ d := Finset.mem_insert_self ..
    have sub : c ⊆ d := Finset.subset_insert ..
    simp only [Spot.lead, Spot.tax, ← q_sub v (-(2*w)) sub h]
    change d.q v (-(2*w)) (T + .exact z a.res) = d.q v (-(2*w)) T + (z + 2*w)*a.e
    rw [← sub_neg_eq_add z]
    obtain ⟨leg,arg⟩ := g' a m'
    have cap : d.e a.res ≤ a.e :=
      mul_le_mul_of_nonneg_right (leg.capacity d arg m') (div_pos E.D_pos E.Z_pos).le
    apply d.saturated _ _ _ _ lo hz cap

    have u : Uses c a.arg := by
      refine arg.level fun p mp lp => ?_
      rcases Finset.mem_insert.mp mp with rfl | t
      · exact False.elim ((Nat.not_succ_le_self _) lp)
      · exact t
    have free : d.Gift v (-(2*w)) (T + .exact (-w) a.res) (.exact (-w) a.pad) :=
      Gift.pad g' m'
        ((Gift.uses u (Gift.floorSpot g' g sub hz v _)).up (l.trans Test.fst_le))
        (Gift.le Test.snd_le)
    rw [q_sub _ _ sub h]
    exact j.symm.le.trans ((d.mono _ _ (add_le_add Test.fst_le le_rfl)).trans (free _ le_rfl))

lemma insert_inc {p} (m : p ∉ c)
    (g : c.Sound) (g' : Sound (insert p c))
    (hw : 0 < w) (hz : -w ≤ z) (v : E.Mode)
    {T : Test (E.port v) E.Ω} (h : Scoped c T) :
    inc (insert p c) v w z T = c.inc v w z T := by
  unfold inc
  rw [show lead (insert p c) w z = p.lead w z + c.lead w z from Finset.sum_insert m,
    map_add, add_assoc, add_comm, insert_q_lead m g g' hw hz v
      ((Scoped.widen_iff.mpr (g.lead w z)).add h) Test.fst_le,
    tax, Finset.sum_insert m, tax]
  ring

end

lemma inc_sub (sub : c ⊆ d) (g : c.Sound) (k : d.Sound)
    (hw : 0 < w) (hz : -w ≤ z) (v : E.Mode)
    {T : Test (E.port v) E.Ω} (h : Scoped c T) :
    d.inc v w z T = c.inc v w z T := by
  classical
  induction c using (measure (fun c : E.Chart => d.card - c.card)).wf.induction with
  | h c ih =>
    by_cases l : d ⊆ c
    · rw [Finset.Subset.antisymm sub l]
    obtain ⟨p,m,min⟩ := (d \ c).exists_min_image Spot.level (Finset.sdiff_nonempty.mpr l)
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp m
    have s : c ⊆ insert p c := Finset.subset_insert ..
    have t := Finset.insert_subset m sub
    have ok : Sound (insert p c) := by
      intro a ma
      rcases Finset.mem_insert.mp ma with e | b
      · obtain rfl := e.symm
        refine ⟨(k _ m).1, (k _ m).2.level fun q mq lq => s ?_⟩
        by_contra n
        exact (Nat.not_succ_le_self _) ((min q (Finset.mem_sdiff.mpr ⟨mq,n⟩)).trans lq)
      · exact ⟨(g _ b).1, (g _ b).2.mono s⟩
    refine (ih _ ?_ t ok (h.mono s)).trans (insert_inc n g ok hw hz v h)
    have := Finset.card_le_card t
    show d.card - _ < d.card - _
    rw [Finset.card_insert_of_notMem n] at this ⊢
    omega

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Prefix -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Linearity of trace prelude. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- Depends only on the first n clock readings. -/
def Cylinder (n : ℕ) {A : Type*} (f : Clock → A) :=
  ∀ ⦃κ κ' : Clock⦄, (∀ i < n, κ i = κ' i) → f κ = f κ'

structure Linear (n : ℕ) (f : Clock → ℝ) : Prop where
  cyl : Cylinder n f
  /-- Additivity of the functional. -/ add_eq (κ y) : f (κ + y) = f κ + f y
  smul_eq (r : ℝ) (κ) : f (r • κ) = r * f κ

namespace Linear
variable {n : ℕ} {f g : Clock → ℝ}

lemma coord {i} (h : i < n) : Linear n (· i) :=
  ⟨fun _ _ k => k _ h,fun _ _ => rfl, fun _ _ => rfl⟩

lemma now : Linear (n+1) Clock.now := coord (Nat.zero_lt_succ _)

lemma rest (h : Linear n f) : Linear (n+1) (fun κ => f κ.rest) :=
  ⟨fun _ _ k => h.cyl (fun _ l => k _ (Nat.succ_lt_succ l)),
   fun _ _ => h.add_eq _ _,fun _ _ => h.smul_eq ..⟩

lemma zero : Linear n (fun _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ => (add_zero _).symm, fun _ _ => (mul_zero _).symm⟩

lemma add (h : Linear n f) (j : Linear n g) : Linear n (fun κ => f κ + g κ) := {
  cyl := fun _ _ k => congrArg₂ _ (h.cyl k) (j.cyl k)
  , add_eq _ _ := by rw [h.add_eq,j.add_eq,add_add_add_comm]
  smul_eq _ _ := by rw [h.smul_eq,j.smul_eq,mul_add]
}

lemma neg (h : Linear n f) : Linear n (fun κ => -f κ) := {
  cyl := fun _ _ k => congrArg _ (h.cyl k)
  , add_eq _ _ := by rw [h.add_eq, neg_add]
  smul_eq _ _ := by rw [h.smul_eq, mul_neg]
}

lemma mul (h : Linear n f) (r : ℝ) : Linear n (fun κ => f κ * r) := {
  cyl := fun _ _ k => congrArg (· * r) (h.cyl k)
  , add_eq _ _ := by rw [h.add_eq, add_mul]
  smul_eq _ _ := by rw [h.smul_eq, mul_assoc]
}

lemma mul_left (h : Linear n f) (r : ℝ) : Linear n (fun κ => r * f κ) := by
  simpa only [mul_comm _ r] using h.mul r

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Clock → ℝ}
    (h : ∀ i ∈ s, Linear n (f i)) :
    Linear n (fun κ => ∑ i ∈ s, f i κ) := by
  simpa [← Finset.sum_apply] using
    (Finset.sum_induction _ _ (fun _ _ => add) zero h : Linear n (∑ i ∈ s, f i))

end Linear

/-- Exact tests at linear depths. -/
inductive Script (n : ℕ) {Ω : Type} : (Clock → Exact Ω) → Prop
  | zero : Script n (fun _ => 0)
  | add {X Y} : Script n X → Script n Y → Script n (fun κ => X κ + Y κ)
  | tap {d} {A : Type} (f : Ω → A) : Linear n d → Script n (fun κ => Test.exact (d κ) f)

namespace Script
variable {n : ℕ} {Ω : Type} {X : Clock → Exact Ω}

lemma rest (h : Script n X) : Script (n+1) (fun κ => X κ.rest) := by
  induction h with
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | tap _ l => exact .tap _ l.rest

lemma sum {ι : Type*} {s : Finset ι} {X : ι → Clock → Exact Ω}
    (h : ∀ i ∈ s, Script n (X i)) : Script n (fun κ => ∑ i ∈ s, X i κ) := by
  simpa [← Finset.sum_apply] using
    (Finset.sum_induction _ _ (fun _ _ => add) zero h : Script n (∑ i ∈ s, X i))

lemma fixed (X : Exact Ω) {d} (l : Linear n d) : Script n (fun κ => X.dil (d κ)) := by
  induction X using Test.plain_induction with
  | zero => exact .zero
  | exact => exact .tap _ (l.mul _)
  | add _ _ i j => simp only [Test.add_dil]; exact i.add j

lemma cyl (h : Script n X) : Cylinder n X := by
  intro κ y l
  induction h with
  | zero => rfl
  | add _ _ i j => exact congrArg₂ _ i j
  | tap _ d => simp only [d.cyl l]

lemma stitch (h : Script n X) {P} (κ y) :
    Test.Stitch (widen (J := P) (X κ)) (X y) (widen (X (κ+y))) := by
  induction h with
  | zero => exact .down .zero (by simp)
  | add _ _ i j => rw [map_add,map_add]; exact i.pair j
  | tap _ d =>
    rw [widen_exact,widen_exact,d.add_eq]
    exact .tap _ _ le_rfl le_rfl le_rfl

lemma smul_eq (h : Script n X) (r : ℝ) (κ) : X (r • κ) = (X κ).dil r := by
  induction h with
  | zero => rfl
  | add _ _ i j => simp only [Test.add_dil,i,j]
  | tap _ d => simp only [d.smul_eq,Test.exact_dil]

end Script

lemma tapsAt_script (rs : List E.Row) : Script (rs.length + 2) (tapsAt rs) := by
  induction rs with
  | nil => exact .zero
  | cons r l ih => exact ih.rest.add (.fixed _ .now)

lemma feesAt_linear (rs : List E.Row) : Linear (rs.length + 2) (feesAt rs) := by
  induction rs with
  | nil => exact .zero
  | cons r l ih => exact ih.rest.add (Linear.now.mul _)

namespace Trace
variable (τ : E.Trace) (c : E.Chart)

abbrev n := τ.rows.length + 2

lemma w_lin : Linear τ.n τ.w := .coord (by unfold n; omega)
lemma z_lin : Linear τ.n τ.z := .coord (by unfold n; omega)

def origin (κ : Clock) := -(2*τ.w κ)
def prolog (κ : Clock) := c.lead (τ.w κ) (τ.z κ) + τ.frozen κ
def offset (κ : Clock) := c.tax (τ.w κ) (τ.z κ) + τ.fee κ

lemma origin_lin : Linear τ.n τ.origin := (τ.w_lin.mul_left 2).neg

lemma prolog_lin : Script τ.n (τ.prolog c) := by
  refine Script.add (Script.sum ?_) (tapsAt_script _)
  rintro (r|a) -
  · exact .tap _ τ.w_lin.neg
  · exact .tap _ τ.z_lin

lemma offset_lin : Linear τ.n (τ.offset c) := by
  refine Linear.add (Linear.sum ?_) ((τ.w_lin.mul _).add (feesAt_linear _))
  rintro (r|a) -
  · exact τ.w_lin.mul _
  · exact (τ.z_lin.add (τ.w_lin.mul_left _)).mul _

lemma bill_eq (v T κ) :
    τ.bill c v T κ =
      c.q v (τ.origin κ) (widen (τ.prolog c κ) + T) - τ.offset c κ + τ.credit v := by
  unfold bill Chart.inc origin prolog offset
  rw [map_add, add_assoc, ← sub_sub]

@[simp] lemma credit_none : τ.credit none = 0 := rfl
@[simp] lemma credit_some (v) : τ.credit (some v) = τ.earned v := rfl

lemma bill_cold (T κ) :
    τ.bill c none T κ =
      c.q none (τ.origin κ) (τ.prolog c κ + T) - τ.offset c κ := by
  rw [bill_eq, Test.widen_plain, credit_none, add_zero]

lemma bill_stitch (v) {X T : Test (E.port v) E.Ω} {Y : Exact E.Ω}
    (h : X.Stitch Y T) (κ y) :
    τ.bill c v T (κ+y) ≤ τ.bill c v X κ + τ.bill c none Y y := by
  rw [bill_eq, bill_eq, bill_cold, τ.origin_lin.add_eq, (τ.offset_lin c).add_eq]
  have := c.stitch v (τ.origin κ) (τ.origin y) (((τ.prolog_lin c).stitch κ y).pair h)
  linarith only [this]

lemma bill_dil (T) {r} (hr : 0 ≤ r) (κ) :
    τ.bill c none (T.dil r) (r • κ) = r * τ.bill c none T κ := by
  rw [bill_cold,bill_cold,τ.origin_lin.smul_eq,(τ.offset_lin c).smul_eq,
    (τ.prolog_lin c).smul_eq, ← Test.add_dil, c.dil _ _ hr, mul_sub]

lemma bill_mono (v) {T U : Test (E.port v) E.Ω} (h : T ≤ U) (κ) :
    τ.bill c v T κ ≤ τ.bill c v U κ := by
  rw [bill_eq, bill_eq]
  exact add_le_add (sub_le_sub (c.mono _ _ (add_le_add le_rfl h)) le_rfl) le_rfl

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Limit -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Bill convergence on valid tests. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace
variable {τ : E.Trace} {c d : E.Chart} {v : E.Mode} {T : Test (E.port v) E.Ω}
  {a : ℝ}

/-- A sound chart carrying the frozen rows. -/
structure Holds (τ : E.Trace) (c : E.Chart) : Prop where
  sound : c.Sound
  rows : ∀ r ∈ τ.rows, Scoped c r.taps

lemma Holds.frozen (h : τ.Holds c) (κ) : Scoped c (τ.frozen κ) := by
  have g := h.rows
  unfold Trace.frozen
  revert g
  induction τ.rows generalizing κ with
  | nil => intro; exact .zero
  | cons r l ih =>
    intro g
    exact (ih _ (fun _ m => g _ (List.mem_cons_of_mem _ m))).add
      (Scoped.dil_iff.mpr (g _ List.mem_cons_self))

lemma Supported.canvas (h : τ.Supported) {s : Set E.Root} (l : ↑τ.roots ⊆ s) :
    ∀ᶠ c in Env.canvas s, τ.Holds c := by
  filter_upwards [eventually_canvas,
    (τ.rows.finite_toSet.eventually_all).mpr (fun _ m => ((h _ m).mono l).canvas)]
    with c hc rows using ⟨hc.1, rows⟩

lemma Supported.charts (h : τ.Supported) :
    ∀ᶠ c in E.charts, τ.Holds c := by
  simpa using h.canvas (Set.subset_univ _)

lemma Holds.bill_stable (h : τ.Holds c) (t : Scoped c T) :
    ∀ᶠ d in E.charts, τ.bill d v T =ᶠ[τ.far] τ.bill c v T := by
  filter_upwards [h.sound.charts,eventually_sound] with d sub g
  filter_upwards [τ.far_pos] with κ pos
  unfold bill
  rw [Chart.inc_sub sub h.sound g pos.1 pos.2 v
    ((Scoped.widen_iff.mpr (h.frozen κ)).add t)]

lemma Holds.limit_iff (h : τ.Holds c) (t : Scoped c T) :
    τ.Limit v T a ↔ Tendsto (τ.bill c v T) τ.far (𝓝 a) := by
  constructor
  · intro g
    obtain ⟨_,s,l⟩ := ((h.bill_stable t).and g).exists
    exact l.congr' s
  · exact fun g => (h.bill_stable t).mono fun _ s => g.congr' s.symm

lemma Limit.unique (h : τ.Limit v T a) {b} (g : τ.Limit v T b) : a = b := by
  obtain ⟨_,l,r⟩ := (Eventually.and h g).exists
  exact tendsto_nhds_unique l r

lemma Limit.q_eq (h : τ.Limit v T a) : τ.q v T = a :=
  h.unique (Classical.epsilon_spec ⟨a,h⟩) |>.symm

private lemma converge {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ} {b}
    (low : ∀ᶠ i in l, b ≤ f i)
    (up : ∀ i a, f i < a → ∀ᶠ j in l, f j < a) :
    Tendsto f l (𝓝 (⨅ i, f i)) ∧ ∀ i, (⨅ j, f j) ≤ f i := by
  have : Nonempty ι := l.nonempty_of_neBot
  have bd : BddBelow (Set.range f) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨i,rfl⟩
    by_contra! h
    obtain ⟨_,t,g⟩ := (low.and (up i b h)).exists
    exact not_lt_of_ge t g
  refine ⟨tendsto_order.2 ⟨?_,?_⟩,ciInf_le bd⟩
  · exact fun _ h => .of_forall fun i => h.trans_le (ciInf_le bd i)
  · intro a h
    obtain ⟨i,t⟩ := exists_lt_of_ciInf_lt h
    exact up i a t

namespace Valid

lemma converge_bill (V : τ.Valid v T) (h : τ.Holds c) (t : Scoped c T) :
    Tendsto (τ.bill c v T) τ.far (𝓝 (τ.q v T)) ∧
      ∀ κ, τ.q v T ≤ τ.bill c v T κ := by
  let b := τ.bill c none (T.solid.dil (-1)) 0
  have low : ∀ᶠ κ in τ.far, -1 - b ≤ τ.bill c v T κ := by
    have g := (h.limit_iff (Scoped.stamp_iff.mpr t)).mp V.base
    filter_upwards [g.eventually (le_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
      with κ l
    have s := τ.bill_stitch c v (T.stitch_dil 1 (-1)) κ 0
    rw [add_zero, add_neg_cancel, Test.dil_zero, Test.dil_one] at s
    exact sub_le_iff_le_add.mpr (le_trans l s)
  have up y a (lt : τ.bill c v T y < a) :
      ∀ᶠ κ in τ.far, τ.bill c v T κ < a := by
    have g := (h.limit_iff (Scoped.stamp_iff.mpr (Scoped.solid_iff.mpr t))).mp V.solid
    filter_upwards [(g.comp (τ.far_sub y)).eventually (gt_mem_nhds (sub_pos.mpr lt))]
      with κ j
    have s := τ.bill_stitch c v (T.stitch_dil 1 0) y (κ-y)
    rw [add_sub_cancel, add_zero, Test.dil_zero, Test.dil_one] at s
    exact s.trans_lt (by rw [add_comm]; exact (lt_sub_iff_add_lt.mp j))
  obtain ⟨l,d⟩ := converge low up
  rw [((h.limit_iff t).mpr l).q_eq]
  exact ⟨l,d⟩

lemma limit (V : τ.Valid v T) : τ.Limit v T (τ.q v T) :=
  (V.supported.charts.and V.based.charts).mono fun _ g => (V.converge_bill g.1 g.2).1

lemma tendsto (V : τ.Valid v T) (h : τ.Holds c) (t : Scoped c T) :
    Tendsto (τ.bill c v T) τ.far (𝓝 (τ.q v T)) :=
  (V.converge_bill h t).1

lemma le_bill (V : τ.Valid v T) (h : τ.Holds c) (t : Scoped c T) (κ) :
    τ.q v T ≤ τ.bill c v T κ :=
  (V.converge_bill h t).2 κ

lemma retime (V : τ.Valid v T) (f) : τ.Valid v (T.retime f) where
  supported := V.supported
  based := Based.retime_iff.mpr V.based
  base := by simpa using V.base
  solid := by simpa using V.solid

lemma dil (V : τ.Valid v T) (r) : τ.Valid v (T.dil r) := V.retime _
lemma shift (V : τ.Valid v T) (r) : τ.Valid v (T.shift r) := V.retime _
lemma stamp (V : τ.Valid v T) (r) : τ.Valid v (T.stamp r) := V.retime _

lemma at_zero (V : τ.Valid v T) : τ.q v (T.stamp 0) = 0 := V.base.q_eq

lemma scale {X : Exact E.Ω} (V : τ.Valid none X) {r : ℝ} (h : 0 ≤ r) :
    τ.p (X.dil r) = r * τ.p X := by
  rcases h.eq_or_lt with e | h
  · rw [← e, Test.dil_zero, zero_mul]
    exact V.at_zero
  obtain ⟨c,l,m⟩ := (Eventually.and V.limit (V.dil r).limit).exists
  refine tendsto_nhds_unique (m.comp (τ.far_smul h)) ?_
  exact (l.const_mul r).congr fun _ => (τ.bill_dil _ _ h.le _).symm

end Valid

namespace Good
variable {X : Exact E.Ω}

lemma valid (g : τ.Good X) (v) : τ.Valid v (widen X) where
  supported := g.supported
  based := Based.widen_iff.mpr g.based
  base := by simpa using g.base v
  solid := by simpa using g.base none

lemma cold (g : τ.Good X) : τ.Valid none X := by simpa using g.valid none

lemma retime (g : τ.Good X) (f) : τ.Good (X.retime f) where
  supported := g.supported
  based := Based.retime_iff.mpr g.based
  base v := by simpa using g.base v

lemma dil (g : τ.Good X) (r) : τ.Good (X.dil r) := g.retime _
lemma shift (g : τ.Good X) (r) : τ.Good (X.shift r) := g.retime _
lemma stamp (g : τ.Good X) (r) : τ.Good (X.stamp r) := g.retime _

lemma at_zero (g : τ.Good X) (v) : τ.q v (widen (X.stamp 0)) = 0 :=
  (g.base v).q_eq

lemma scale (g : τ.Good X) {r} (h : 0 ≤ r) : τ.p (X.dil r) = r * τ.p X :=
  g.cold.scale h

end Good
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Bid -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Bid calculus on limiting bill upper bounds. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace

/-- A trace price upper estimate. No validity, no support assumptions.
Can be constructed by stitching and discounting. -/
def Bid (τ : E.Trace) (v : E.Mode) (T : Test (E.port v) E.Ω) (x : ℝ) : Prop :=
  ∀ b, x < b → ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, τ.bill c v T κ ≤ b

variable {τ : E.Trace} {v : E.Mode} {X Y Z T U : Test (E.port v) E.Ω} {x y : ℝ}
  {A B C : Exact E.Ω}

lemma split_add {z : ℝ} (h : x+y < z) : ∃ a b, x < a ∧ y < b ∧ a+b ≤ z := by
  obtain ⟨a,x,lt⟩ := exists_between (lt_sub_iff_add_lt.mpr h)
  exact ⟨a,z-a,x,by linarith only [lt], by linarith only⟩

lemma Valid.bid (V : τ.Valid v T) : τ.Bid v T (τ.q v T) :=
  fun _ l => Eventually.mono V.limit fun _ h => h.eventually (ge_mem_nhds l)

lemma Good.bid (g : τ.Good A) : τ.Bid none A (τ.p A) := g.cold.bid

lemma Good.bidW (g : τ.Good A) (v) : τ.Bid v (widen A) (τ.q v (widen A)) :=
  (g.valid v).bid

namespace Bid

lemma mono (h : τ.Bid v T x) (l : x ≤ y) : τ.Bid v T y :=
  fun _ b => h _ (l.trans_lt b)

lemma bound (h : τ.Bid v T x) (V : τ.Valid v T) : τ.q v T ≤ x := by
  refine le_of_forall_gt_imp_ge_of_dense fun b l => ?_
  obtain ⟨_,i,j⟩ := ((h b l).and V.limit).exists
  exact le_of_tendsto j i

lemma cold (h : τ.Bid none A x) (g : τ.Good A) : τ.p A ≤ x := h.bound g.cold

lemma down (h : τ.Bid v T x) (l : U ≤ T) : τ.Bid v U x :=
  fun _ b => (h _ b).mono fun _ j => j.mono fun _ k => (τ.bill_mono _ _ l _).trans k

lemma stitch (h : τ.Bid v X x) (k : τ.Bid none A y) (s : X.Stitch A T) :
    τ.Bid v T (x+y) := by
  intro _ l
  obtain ⟨a,b,i,j,t⟩ := split_add l
  filter_upwards [h a i,k b j] with c g p
  let half (κ : Clock) := (2:ℝ)⁻¹ • κ
  have z : Tendsto half τ.far τ.far := τ.far_smul (by positivity)
  filter_upwards [z.eventually g,z.eventually p] with κ r m
  rw [show κ = half κ + half κ by simp [half, ← add_smul]; norm_num]
  exact (τ.bill_stitch _ _ s _ _).trans ((add_le_add r m).trans t)

lemma discount (h : τ.Bid v X x) (k : τ.Discount v Y X y) :
    τ.Bid v Y (x+y) := by
  intro _ l
  obtain ⟨a,b,i,j,t⟩ := split_add l
  filter_upwards [h a i,k b j] with c g p

  filter_upwards [g,p] with κ r m
  specialize m 0
  rw [add_zero, add_zero] at m
  exact m.trans ((add_le_add r le_rfl).trans t)

end Bid

namespace Discount

lemma mono (h : τ.Discount v X Y x) (l : x ≤ y) : τ.Discount v X Y y :=
  fun _ b => h _ (l.trans_lt b)

lemma le (l : X ≤ Y) : τ.Discount v X Y 0 :=
  fun _ b => .of_forall fun _ => .of_forall fun _ _ =>
    (τ.bill_mono _ _ (add_le_add l le_rfl) _).trans (le_add_of_nonneg_right b.le)

lemma trans (h : τ.Discount v X Y x) (k : τ.Discount v Y Z y) :
    τ.Discount v X Z (x+y) := by
  intro _ l
  obtain ⟨a,b,i,j,t⟩ := split_add l
  filter_upwards [h a i,k b j] with c g p
  filter_upwards [g,p] with κ r m
  intro T
  linarith only [t,r T,m T]

lemma down (h : τ.Discount v X Y x) (l : Z ≤ X) : τ.Discount v Z Y x := by
  simpa using (le l).trans h

lemma up (h : τ.Discount v X Y x) (l : Y ≤ Z) : τ.Discount v X Z x := by
  simpa using h.trans (le l)

lemma right (h : τ.Discount v X Y x) (Z) : τ.Discount v (X+Z) (Y+Z) x :=
  fun _ b => (h _ b).mono fun _ j => j.mono fun _ k T => by rw [add_assoc,add_assoc]; exact k _

lemma left (h : τ.Discount v X Y x) (Z) : τ.Discount v (Z+X) (Z+Y) x := by
  rw [add_comm Z X, add_comm Z Y]
  exact h.right _

lemma append (h : τ.Discount v X Y x) (l : Y ≤ T) : τ.Discount v (T+X) T x :=
  (h.left _).up (Test.add_le.mpr ⟨le_rfl,l⟩)

lemma add (h : τ.Discount v X Z x) (k : τ.Discount v Y Z y) :
    τ.Discount v (X+Y) Z (x+y) :=
  (h.right _).trans (k.append le_rfl)

lemma sum {ι : Type*} {s : Finset ι} {X : ι → Test (E.port v) E.Ω} {x : ι → ℝ}
    (h : ∀ i ∈ s, τ.Discount v (X i) Z (x i)) :
    τ.Discount v (∑ i ∈ s, X i) Z (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .le Test.nonneg
  | @insert i s n ih =>
    rw [Finset.sum_insert n,Finset.sum_insert n]
    exact (h i (by simp)).add (ih fun _ m => h _ (Finset.mem_insert_of_mem m))

lemma bound (h : τ.Discount v X Y x) (g : τ.Valid v X) (k : τ.Valid v Y) :
    τ.q v X ≤ τ.q v Y + x :=
  (k.bid.discount h).bound g

end Discount

namespace May

lemma discount (h : τ.May A B x) (v) : τ.Discount v (widen A) (widen B) x :=
  (h v).down (Test.widen_mono Test.snd_le)

lemma cold (h : τ.May A B x) : τ.Discount none A B x := by simpa using h.discount none

lemma of_discount (h : ∀ v, τ.Discount v (widen A) (widen B) x) :
    τ.May A B x := by
  intro v
  rw [map_add]
  exact (h v).append le_rfl

lemma mono (h : τ.May A B x) (l : x ≤ y) : τ.May A B y :=
  fun v => (h v).mono l

lemma le (l : A ≤ B) : τ.May A B :=
  of_discount fun _ => .le (Test.widen_mono l)

lemma down (h : τ.May A B x) (l : C ≤ A) : τ.May C B x :=
  of_discount fun _ => (h.discount _).down (Test.widen_mono l)

lemma up (h : τ.May A B x) (l : B ≤ C) : τ.May A C x :=
  of_discount fun _ => (h.discount _).up (Test.widen_mono l)

lemma keep (h : τ.May A B x) : τ.May (B+A) B x := of_discount h

lemma trans (h : τ.May A B x) (k : τ.May B C y) : τ.May A C (x+y) :=
  of_discount fun _ => (h.discount _).trans (k.discount _)

/-- Append a new read, then continue. -/
lemma bind (h : τ.May A B x) (k : τ.May C (B+A) y) : τ.May C B (x+y) := by
  rw [add_comm]
  exact k.trans h.keep

lemma add (h : τ.May A C x) (k : τ.May B C y) : τ.May (A+B) C (x+y) :=
  of_discount fun _ => by rw [map_add]; exact (h.discount _).add (k.discount _)

lemma sum {ι : Type*} {s : Finset ι} {A : ι → Exact E.Ω} {x : ι → ℝ}
    (h : ∀ i ∈ s, τ.May (A i) C (x i)) :
    τ.May (∑ i ∈ s, A i) C (∑ i ∈ s, x i) :=
  of_discount fun _ => by rw [map_sum]; exact .sum fun i m => (h i m).discount _

end May

namespace Bid

lemma useW (h : τ.Bid v T x) (k : τ.May A B y) (l : widen B ≤ T) :
    τ.Bid v (T + widen A) (x+y) :=
  h.discount ((k.discount _).append l)

lemma use (h : τ.Bid none C x) (k : τ.May A B y) (l : B ≤ C) :
    τ.Bid none (C+A) (x+y) :=
  h.discount (k.cold.append l)

lemma freeW (h : τ.Bid v T x) (k : τ.May A B) (l : widen B ≤ T) :
    τ.Bid v (T + widen A) x := by simpa using h.useW k l

lemma free (h : τ.Bid none C x) (k : τ.May A B) (l : B ≤ C) :
    τ.Bid none (C+A) x := by simpa using h.use k l

end Bid
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Knowledge -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Free knowledge and valid generator calculus. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace
variable {τ : E.Trace} {v : E.Mode} {X Y : Test (E.port v) E.Ω}
  {A B C : Exact E.Ω} {a : ℝ}

lemma limit_of_eventually (g : τ.Supported) (x : Based τ.roots X)
    (h : ∀ S ∈ 𝓝 a, ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, τ.bill c v X κ ∈ S) :
    τ.Limit v X a := by
  filter_upwards [g.charts,x.charts] with c p t
  intro S hs
  obtain ⟨_,s,b⟩ := ((p.bill_stable t).and (h S hs)).exists
  exact (s.and b).mono fun κ k => show τ.bill c v X κ ∈ S by rw [← k.1]; exact k.2

lemma Limit.discount (h : τ.Limit v Y a)
    (g : τ.Supported) (x : Based τ.roots X)
    (l : τ.Discount v X Y 0) (r : τ.Discount v Y X 0) : τ.Limit v X a := by
  refine limit_of_eventually g x fun S hs => ?_
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [h,l _ (half_pos pos),r _ (half_pos pos)] with c t u b
  filter_upwards [t.eventually (Metric.ball_mem_nhds a (half_pos pos)),u,b] with κ p i j
  specialize i 0
  specialize j 0
  simp only [add_zero] at i j
  apply ball
  simp only [Metric.mem_ball,Real.dist_eq,abs_lt] at p ⊢
  constructor <;> linarith only [i,j,p.1,p.2]

namespace Knows

lemma may (h : τ.Knows A B) (d) : τ.May (A.stamp d) (B.stamp d) := by
  intro v
  rw [add_comm]
  exact h.free d v

lemma mk' (b : ∀ {s : Set E.Root}, ↑τ.roots ⊆ s → Based s B → Based s A)
    (f : ∀ d, τ.May (A.stamp d) (B.stamp d)) : τ.Knows A B where
  based := b
  free d v := by rw [add_comm]; exact f d v

/-- If determined after forgetting depths. -/
lemma blind (l : A.stamp 0 ≤ B.stamp 0) : τ.Knows A B := by
  refine mk' (fun _ b => Based.stamp_iff.mp ((Based.stamp_iff.mpr b).down l)) fun d => ?_
  exact .le (by simpa using Test.stamp_mono d l)

lemma le (l : A ≤ B) : τ.Knows A B := blind (Test.stamp_mono _ l)

lemma refl : τ.Knows A A := le le_rfl

lemma trans (h : τ.Knows A B) (k : τ.Knows B C) : τ.Knows A C :=
  mk' (fun l b => h.based l (k.based l b)) (fun d => by simpa using (h.may d).trans (k.may d))

lemma down (h : τ.Knows A B) (l : C ≤ A) : τ.Knows C B := (le l).trans h

lemma up (h : τ.Knows A B) (l : B ≤ C) : τ.Knows A C := h.trans (le l)

lemma add (h : τ.Knows A C) (k : τ.Knows B C) : τ.Knows (A+B) C :=
  mk' (fun l b => (h.based l b).add (k.based l b))
    (fun d => by simpa using (h.may d).add (k.may d))

lemma bind (h : τ.Knows A B) (k : τ.Knows C (B+A)) : τ.Knows C B :=
  k.trans (refl.add h)

lemma zero : τ.Knows 0 A := le Test.nonneg

lemma sum {ι : Type*} {s : Finset ι} {A : ι → Exact E.Ω}
    (h : ∀ i ∈ s, τ.Knows (A i) B) : τ.Knows (∑ i ∈ s, A i) B :=
  Finset.sum_induction _ (fun x => τ.Knows x B) (fun _ _ => add) zero h

lemma add_iff : τ.Knows (A+B) C ↔ τ.Knows A C ∧ τ.Knows B C :=
  ⟨fun h => ⟨h.down Test.fst_le,h.down Test.snd_le⟩, fun h => h.1.add h.2⟩

lemma sum_iff {ι : Type*} {s : Finset ι} {A : ι → Exact E.Ω} :
    τ.Knows (∑ i ∈ s, A i) B ↔ ∀ i ∈ s, τ.Knows (A i) B :=
  ⟨fun h _ m => h.down (Test.le_sum m), sum⟩

lemma congr {A' B'} (l : A.stamp 0 = A'.stamp 0) (r : B.stamp 0 = B'.stamp 0) :
    τ.Knows A B ↔ τ.Knows A' B' :=
  ⟨fun h => ((blind l.ge).trans h).trans (blind r.le),
    fun h => ((blind l.le).trans h).trans (blind r.ge)⟩

@[simp] lemma stamp_l {d} : τ.Knows (A.stamp d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma stamp_r {d} : τ.Knows A (B.stamp d) ↔ τ.Knows A B :=
  congr rfl (by simp)

@[simp] lemma shift_l {d} : τ.Knows (A.shift d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma shift_r {d} : τ.Knows A (B.shift d) ↔ τ.Knows A B :=
  congr rfl (by simp)

@[simp] lemma dil_l {d} : τ.Knows (A.dil d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma dil_r {d} : τ.Knows A (B.dil d) ↔ τ.Knows A B :=
  congr rfl (by simp)

@[simp] lemma retime_l {d} : τ.Knows (A.retime d) B ↔ τ.Knows A B :=
  congr (by simp) rfl
@[simp] lemma retime_r {d} : τ.Knows A (B.retime d) ↔ τ.Knows A B :=
  congr rfl (by simp)

lemma on_trace (h : τ.Knows A B) : Based τ.roots B → Based τ.roots A :=
  h.based (Set.Subset.refl _)

end Knows

variable {F G H : Type} {f : E.Ω → F} {g : E.Ω → G}

lemma knows_tap {d} : τ.Knows (tap f d) B ↔ τ.Live B f :=
  Knows.congr rfl rfl

namespace Live

lemma tap (h : τ.Live B f) (d) : τ.Knows (Env.tap f d) B := knows_tap.mpr h

lemma at_depth (h : τ.Live B f) (d) : τ.May (Env.tap f d) (B.stamp d) :=
  h.may d

lemma of (h : τ.Live B f) (k : ∀ x y, f x = f y → g x = g y) : τ.Live B g :=
  h.down (Test.exact_le.mpr fun _ _ a => k _ _ (a.eq le_rfl))

lemma map (h : τ.Live B f) (k : F → G) : τ.Live B (k ∘ f) :=
  h.of fun _ _ => congrArg k

lemma map₂ (h : τ.Live B f) (j : τ.Live B g) (k : F → G → H) :
    τ.Live B (fun x => k (f x) (g x)) :=
  (h.add j).down (Test.exact_le.mpr fun _ _ a => congrArg₂ k (a.eq Test.fst_le) (a.eq Test.snd_le))

lemma pair (h : τ.Live B f) (j : τ.Live B g) : τ.Live B (fun x => (f x, g x)) :=
  h.map₂ j _

lemma pi {ι : Type} [Finite ι] {F : ι → Type} {f : E.Ω → ∀ i, F i}
    (h : ∀ i, τ.Live B (fun x => f x i)) : τ.Live B f := by
  let := Fintype.ofFinite ι
  let t (i : ι) := Env.tap (fun x => f x i)
  have s : τ.Knows (∑ i, t i) B := .sum fun i _ => h i
  exact s.down (Test.exact_le.mpr fun _ _ a =>
    funext fun i => a.eq (Test.le_sum (T := t) (Finset.mem_univ i)))

lemma pull (h : τ.Live B f) (T : Exact F) : τ.Knows (T.pull f) B := by
  induction T using Test.plain_induction with
  | zero => exact .zero
  | exact => exact tap (h.map _) _
  | add _ _ i j => rw [Test.add_pull]; exact i.add j

lemma on (h : τ.Live B f) (b : Based τ.roots B) : On τ.roots f :=
  Based.exact_iff.mp (h.on_trace b)

end Live

namespace Good

lemma transfer (g : τ.Good A) (l : τ.Knows B A) (r : τ.Knows A B) :
    τ.Good B where
  supported := g.supported
  based := l.on_trace g.based
  base v := (g.base v).discount g.supported
    (Based.widen_iff.mpr (Based.stamp_iff.mpr (l.on_trace g.based)))
    ((l.may _).discount _) ((r.may _).discount _)

lemma add (g : τ.Good A) (l : τ.Knows B A) : τ.Good (A+B) :=
  g.transfer (.add .refl l) (.le Test.fst_le)

lemma tap (g : τ.Good A) (l : τ.Live A f) (d) : τ.Good (A + Env.tap f d) :=
  g.add (l.tap d)

/-- Validity of sandwich between an anchor and data known from that anchor.
Lower bound via a discount, not necessarily containment of the anchor. -/
lemma sandwich (g : τ.Good A) (h : τ.Knows X.solid A)
    (r : τ.Knows A X.solid)
    (low : τ.Discount v (widen (A.stamp 0)) (X.stamp 0) 0) :
    τ.Valid v X where
  supported := g.supported
  based := Based.solid_iff.mp (h.on_trace g.based)
  base := (g.base v).discount g.supported
    (Based.stamp_iff.mpr (Based.solid_iff.mp (h.on_trace g.based)))
    (((h.may _).discount _).down (by simpa using Test.le_solid (X.stamp 0)))
    low
  solid := (g.transfer h r).cold.base

lemma contains (g : τ.Good A) (h : τ.Knows X.solid A)
    (low : widen (A.stamp 0) ≤ X.stamp 0) : τ.Valid v X :=
  g.sandwich h (.blind (by simpa using Test.solid_mono low)) (.le low)

lemma valid_add (g : τ.Good A) (h : τ.Knows X.solid A) :
    τ.Valid v (widen A + X) :=
  g.contains (by simpa using Knows.refl.add h) (by simp)

lemma valid_pull (g : τ.Good A) (h : τ.Live A f) (T : Test (E.port v) F) :
    τ.Valid v (widen A + T.pull f) :=
  g.valid_add (by rw [Test.pull_solid]; exact h.pull _)

end Good

namespace Valid

lemma solid_valid (V : τ.Valid v X) : τ.Valid none X.solid where
  supported := V.supported
  based := Based.solid_iff.mpr V.based
  base := V.solid
  solid := by simpa using V.solid

/-- Transfer validity by upper and lower price comparisons at depth zero. -/
lemma transfer (V : τ.Valid v X)
    (h : τ.Knows Y.solid X.solid)
    (r : τ.Knows X.solid Y.solid)
    (l : τ.Discount v (Y.stamp 0) (X.stamp 0) 0)
    (k : τ.Discount v (X.stamp 0) (Y.stamp 0) 0) : τ.Valid v Y := by
  have y := h.on_trace V.solid_valid.based
  exact ⟨V.supported,Based.solid_iff.mp y,
    V.base.discount V.supported (Based.stamp_iff.mpr (Based.solid_iff.mp y)) l k,
    V.solid.discount V.supported (Based.stamp_iff.mpr y) (h.may _).cold (r.may _).cold⟩

lemma equivalent (V : τ.Valid v X)
    (l : Y.stamp 0 ≤ X.stamp 0) (r : X.stamp 0 ≤ Y.stamp 0) : τ.Valid v Y :=
  V.transfer (.blind (by simpa using Test.solid_mono l)) (.blind (by simpa using Test.solid_mono r))
    (.le l) (.le r)

/-- May append data known from part of hot test. -/
lemma add (V : τ.Valid v X)
    (h : τ.Knows Y.solid A)
    (l : widen (A.stamp 0) ≤ X.stamp 0) :
    τ.Valid v (X + Y) := by
  have k : τ.Knows A X.solid := .blind (by simpa using Test.solid_mono l)
  apply V.transfer
  · rw [Test.add_solid]; exact .add .refl (h.trans k)
  · rw [Test.add_solid]; exact .le Test.fst_le
  · rw [Test.add_stamp]
    exact (((h.may _).discount _).down
      (by simpa using Test.le_solid (Y.stamp 0))).append l
  · rw [Test.add_stamp]; exact .le Test.fst_le

lemma stitch (V : τ.Valid v X)
    (W : τ.Valid v Y) (U : τ.Valid none A) (s : Y.Stitch A X) :
    τ.q v X ≤ τ.q v Y + τ.p A := (W.bid.stitch U.bid s).bound V

lemma mono (V : τ.Valid v X) (W : τ.Valid v Y) (l : X ≤ Y) :
    τ.q v X ≤ τ.q v Y := (W.bid.down l).bound V

end Valid
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Declare -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Construct price discounts from raw estimates; split pad and residual. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace

variable {v : E.Mode} {X Y : Test (E.port v) E.Ω} {x : ℝ} {A B : Exact E.Ω}

lemma Discount.of_bill (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T,
      τ.bill c v (X+T) κ ≤ τ.bill c v (Y+T) κ + x) :
    τ.Discount v X Y x :=
  fun _ l => h.mono fun _ g => g.mono fun _ k T =>
    (k T).trans (add_le_add le_rfl l.le)

lemma Discount.of_raw (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, ∀ T, widen (τ.prolog c κ) ≤ T →
      c.q v (τ.origin κ) (T + X) ≤ c.q v (τ.origin κ) (T + Y) + x) :
    τ.Discount v X Y x := by
  apply of_bill
  filter_upwards [h] with c g
  filter_upwards [g] with κ k
  intro T
  rw [add_comm X,add_comm Y,bill_eq,bill_eq,← add_assoc,← add_assoc _ T Y]
  linarith only [k (widen (τ.prolog c κ)+T) Test.fst_le]

lemma Discount.prefetch (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, X ≤ widen (τ.prolog c κ) + Y) :
    τ.Discount v X Y 0 :=
  .of_raw τ (h.mono fun c g => g.mono fun κ k T t => by
    rw [add_zero]
    exact c.mono _ _ (Test.add_le.mpr ⟨Test.fst_le,k.trans (add_le_add t le_rfl)⟩))

lemma May.of_raw (τ : E.Trace)
    (h : ∀ᶠ c : E.Chart in E.charts, ∀ v u (T : Test (E.port v) E.Ω),
      c.q v u (T + widen A) ≤ c.q v u (T + widen B) + x) :
    τ.May A B x :=
  of_discount fun v => .of_raw τ (h.mono fun _ g => .of_forall fun _ T _ => g v _ T)

lemma May.prefetch (τ : E.Trace)
    (h : ∀ᶠ c in E.charts, ∀ᶠ κ in τ.far, A ≤ τ.prolog c κ + B) :
    τ.May A B :=
  of_discount fun _ => .prefetch τ (h.mono fun _ g =>
    g.mono fun _ l => by rw [← map_add]; exact Test.widen_mono l)

lemma Discount.of_ctx (τ : E.Trace)
    (h : ∀ᶠ c : E.Chart in E.charts, ∀ u T,
      c.ctx.Q v (fun _ => u) (T + (X.dil E.D).pull c.emb) ≤
        c.ctx.Q v (fun _ => u) (T + (Y.dil E.D).pull c.emb) + x * E.Z) :
    τ.Discount v X Y x := by
  apply of_raw
  filter_upwards [h] with c g
  refine .of_forall fun _ T _ => ?_
  unfold Chart.q
  rw [div_le_iff₀ E.Z_pos, add_mul, div_mul_cancel₀ _ E.Z_pos.ne']
  simp only [Test.add_dil, Test.add_pull]
  exact g _ _

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k

lemma May.cap (τ : E.Trace) {F : Type} {f : E.Ω → F}
    (h : ∀ᶠ c : E.Chart in E.charts, c.e f ≤ x)
    {a b : ℝ} (l : a ≤ b) :
    τ.May (tap f b) (tap f a) ((b-a)*x) := by
  refine of_discount fun v => .of_ctx τ ?_
  filter_upwards [h] with c g
  intro u T
  simp only [tap,widen_exact,Test.exact_dil,Test.exact_pull]
  have p := sub_nonneg.mpr l
  have k := c.ctx.Q_growth v (fun _ => u) T (f := f ∘ c.emb) (d := E.D*a)
    le_rfl (mul_nonneg E.D_pos.le p)
  rw [Test.exact_shift,show E.D*a + E.D*(b-a) = E.D*b by ring] at k
  refine k.trans (add_le_add le_rfl ?_)
  unfold Chart.e at g
  rw [← mul_div_assoc, div_le_iff₀ E.Z_pos] at g
  linarith only [mul_le_mul_of_nonneg_left g p]

lemma may_pad (τ : E.Trace) {a} (h : ∀ᶠ c in E.charts, Spot.key a ∈ c) (d) :
    τ.May (tap a.pad d) (tap a.arg d) := by
  refine Trace.May.of_discount fun v => .of_raw τ ?_
  filter_upwards [h, eventually_sound] with c m g
  filter_upwards [τ.far_z.eventually (eventually_ge_atTop d)] with κ l
  intro T t
  simp only [tap,widen_exact,add_zero]
  have r : tap a.res d ≤ τ.prolog c κ :=
    (Test.exact_mono l).trans ((Chart.part m _ _).trans Test.fst_le)
  have gift : c.Gift v (τ.origin κ) (T + .exact d a.arg) (.exact d a.pad) :=
    .pad g m (.le Test.snd_le) (.le ((Test.widen_mono r).trans (t.trans Test.fst_le)))
  exact (c.mono _ _ (add_le_add Test.fst_le le_rfl)).trans (gift _ le_rfl)

end Trace

namespace Enabled
variable {k : E.Kind} {f : E.Ω → E.Arg k}

lemma pad (h : Enabled k f) (τ : E.Trace) (d) :
    τ.May (tap (E.split k f) d) (tap f d) := by
  by_cases const : ∀ x y, f x = f y
  · rw [split_of_const const]
    exact .le (Test.exact_le.mpr fun _ _ _ => rfl)
  push Not at const
  obtain ⟨n,u,j⟩ := h.support.exists_first const
  rw [j.split_eq, ← j.2.1]
  exact τ.may_pad (h.key_charts j) d

lemma live (h : Enabled k f) (τ : E.Trace) : τ.Live (tap f) (E.split k f) :=
  Trace.Knows.mk'
    (fun _ b => Based.exact_iff.mpr ((Based.exact_iff.mp b).split h))
    (h.pad τ)

lemma residual (h : Enabled k f) (τ : E.Trace) (d) :
    τ.May (tap (fun x => E.residual k (f x) (E.split k f x)) d) 0 := by
  by_cases const : ∀ x y, f x = f y
  · rw [split_of_const const]
    exact .le (Test.exact_le.mpr fun _ _ _ => congrArg₂ _ (const _ _) rfl)
  push Not at const
  obtain ⟨n,u,j⟩ := h.support.exists_first const
  rw [j.split_eq, ← j.2.1]

  refine .prefetch τ ?_
  filter_upwards [h.key_charts j] with c m
  filter_upwards [τ.far_z.eventually (eventually_ge_atTop d)] with κ l
  rw [add_zero]
  exact (Test.exact_mono l).trans ((Chart.part m _ _).trans Test.fst_le)

end Enabled

lemma Trace.Live.split {k : E.Kind} {f : E.Ω → E.Arg k}
    {τ : E.Trace} {A} (l : τ.Live A f) (h : Enabled k f) :
    τ.Live A (E.split k f) := (h.live τ).trans l

end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Start -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Prices at the start trace. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

variable {P : Flow.Ports} {s : Finset E.Root} {v : E.Mode}

namespace Chart

/-- All chart symbols at specified times. -/
def feed (c : E.Chart) (t : E.Spot → ℝ) : Exact E.Ω :=
  ∑ p ∈ c, Test.exact (t p) p.sym

lemma scoped_feed (c : E.Chart) (t) : Scoped c (c.feed t) :=
  Scoped.sum_iff.mpr fun _ m => Scoped.exact_iff.mpr (Uses.spot m)

lemma ready_feed (c : E.Chart) (v : E.Mode) {u : ℝ} (T)
    {t : E.Spot → ℝ} (h : ∀ p ∈ c, u ≤ t p) :
    c.q v u (widen (c.feed t) + T) =
      c.atQ v t T + ∑ p ∈ c, (t p - u)*p.e := by
  rw [add_comm]
  simpa [feed] using ready c v u T h

lemma read_le_feed (c : E.Chart) (d) : tap c.read d ≤ c.feed (fun _ => d) :=
  Test.exact_le.mpr fun _ _ a => funext fun p => a.eq (Test.le_sum
    (T := fun p => Test.exact d p.sym) p.2)

/-- Anything using only ordinary support in chart can be read from feed. -/
lemma le_feed {c : E.Chart} {X : Exact E.Ω} (h : Scoped c X) (d) :
    X.stamp d ≤ c.feed (fun _ => d) := by
  induction X using Test.plain_induction with
  | zero => exact Test.nonneg

  | exact =>
    exact Test.exact_le.mpr fun _ _ a => Scoped.exact_iff.mp h fun _ m =>
      a.eq (Test.le_sum (T := fun p => Test.exact d p.sym) m)
  | add _ _ i j =>
    rw [Test.add_stamp]
    obtain ⟨g,k⟩ := Scoped.add_iff.mp h
    exact Test.add_le.mpr ⟨i g,j k⟩

@[simp] lemma roots_feed (s : Finset E.Root) (d) :
    (roots s).feed (fun _ => d) = rootsTest s d := by
  unfold feed roots
  rw [Finset.sum_map]; rfl

@[simp] lemma feed_stamp (c : E.Chart) (t) (d) :
    (c.feed t).stamp d = c.feed (fun _ => d) := by simp [feed]

lemma sum_roots_e (s : Finset E.Root) :
    ∑ p ∈ roots s, p.e = ∑ r ∈ s, r.e := by
  rw [roots,Finset.sum_map]; rfl

lemma roots_inc (s : Finset E.Root) (v : E.Mode) {w : ℝ} (h : 0 ≤ w) (z T) :
    (roots s).inc v w z T = (roots s).q v (-w) T := by
  have e : (roots s).lead w z = (roots s).feed (fun _ => -w) := by
    unfold lead feed roots
    rw [Finset.sum_map,Finset.sum_map]; rfl
  rw [inc,e,ready_feed _ _ _ (fun _ _ => show -(2*w) ≤ -w by linarith),
    atQ_const,add_sub_assoc,add_eq_left]
  unfold tax roots
  rw [sub_eq_zero,Finset.sum_map,Finset.sum_map]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [show -w - -(2*w) = w by ring]
  rfl

end Chart

@[simp] lemma rootsTest_stamp (s : Finset E.Root) (d b) :
    (rootsTest s d).stamp b = rootsTest s b := by simp [rootsTest]

lemma scoped_rootsTest (s : Finset E.Root) (d) :
    Scoped (Chart.roots s) (rootsTest s d) := by
  simpa using (Chart.roots s).scoped_feed (fun _ => d)

lemma Scoped.based {T : Test P E.Ω} {c : E.Chart} {s : Set E.Root}
    (h : Scoped c T) (g : c.Sound) (w : c.Within s) : Based s T :=
  fun _ m => ⟨_,g,w,h _ m⟩

lemma Scoped.roots_based {T : Test P E.Ω} (h : Scoped (Chart.roots s) T) :
    Based s T := h.based (Chart.sound_roots _) (Chart.within_roots _)

namespace Trace

@[simp] lemma roots_start (s : Finset E.Root) : (start s).roots = s := rfl
@[simp] lemma rows_start (s : Finset E.Root) : (start s).rows = [] := rfl
@[simp] lemma earned_start (s : Finset E.Root) : (start s).earned = 0 := rfl
@[simp] lemma credit_start (s : Finset E.Root) (v) : (start s).credit v = 0 := by
  cases v <;> rfl
@[simp] lemma frozen_start (s : Finset E.Root) (κ) : (start s).frozen κ = 0 := rfl
@[simp] lemma fee_start (s : Finset E.Root) (κ) :
    (start s).fee κ = (start s).w κ * ∑ r ∈ s, r.e := by simp [fee,feesAt]

lemma bill_start (s : Finset E.Root) (c : E.Chart) (v T κ) :
    (start s).bill c v T κ =
      c.inc v ((start s).w κ) ((start s).z κ) T - (start s).w κ * ∑ r ∈ s, r.e := by
  simp [bill]

lemma start_limit {T : Test (E.port v) E.Ω} (h : Scoped (Chart.roots s) T) (t : E.Spot → ℝ) :
    (start s).Limit v (widen ((Chart.roots s).feed t) + T)
      ((Chart.roots s).atQ v t T + ∑ p ∈ Chart.roots s, t p * p.e) := by
  have g : (start s).Holds (Chart.roots s) := ⟨Chart.sound_roots _, by simp⟩
  refine (g.limit_iff ((Scoped.widen_iff.mpr (Chart.scoped_feed _ t)).add h)).mpr ?_
  apply tendsto_const_nhds.congr'
  obtain ⟨b,low⟩ := ((Chart.roots s).finite_toSet.image t).bddBelow
  filter_upwards [(start s).far_pos, (start s).far_w.eventually (eventually_ge_atTop (-b))]
    with κ pos l
  rw [bill_start,Chart.roots_inc _ _ pos.1.le,
    Chart.ready_feed _ _ _ (fun _ m => (neg_le.mp l).trans (low (Set.mem_image_of_mem _ m)))]
  simp only [sub_neg_eq_add,add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,Chart.sum_roots_e]
  ring

lemma start_q {T : Test (E.port v) E.Ω} (h : Scoped (Chart.roots s) T) (t : E.Spot → ℝ) :
    (start s).q v (widen ((Chart.roots s).feed t) + T) =
      (Chart.roots s).atQ v t T + ∑ p ∈ Chart.roots s, t p * p.e :=
  (start_limit h t).q_eq

lemma start_q_roots {T : Test (E.port v) E.Ω} (h : Scoped (Chart.roots s) T) (d) :
    (start s).q v (widen (rootsTest s d) + T) =
      (Chart.roots s).q v d T + d * ∑ r ∈ s, r.e := by
  simpa [← Finset.mul_sum, Chart.sum_roots_e] using start_q h (fun _ => d)

lemma price_roots (s : Finset E.Root) (d) (v) :
    (start s).q v (widen (rootsTest s d)) = d * ∑ r ∈ s, r.e := by
  simpa using start_q_roots (s := s) (v := v) Scoped.zero d

lemma good_roots (s : Finset E.Root) (d) : (start s).Good (rootsTest s d) where
  supported := by simp [Supported]
  based := (scoped_rootsTest s d).roots_based
  base v := by
    simpa using start_limit (s := s) (v := v) Scoped.zero (fun _ => 0)

lemma knows_roots (τ : E.Trace) {A} (h : Scoped (Chart.roots s) A) (d) :
    τ.Knows A (rootsTest s d) :=
  .blind (by simpa using Chart.le_feed h 0)

lemma live_uses {τ : E.Trace} {A : Exact E.Ω} {c : E.Chart}
    {F : Type} {f : E.Ω → F} (h : Uses c f)
    (l : ∀ p ∈ c, τ.Live A p.sym) : τ.Live A f :=
  (Knows.sum l).down (Test.exact_le.mpr fun _ _ a =>
    h fun _ m => a.eq (Test.le_sum (T := fun p => Test.exact 0 p.sym) m))

lemma live_spot (τ : E.Trace) {c : E.Chart} (g : c.Sound) (w : c.Within s)
    (d) (p) (m : p ∈ c) : τ.Live (rootsTest s d) p.sym := by
  induction p using (measure (Spot.level (E := E))).wf.induction with
  | h p ih =>
    cases p with
    | root r =>
      exact τ.knows_roots (Scoped.exact_iff.mpr (Uses.spot (Chart.mem_roots.mpr (w _ m)))) d
    | key a =>
      obtain ⟨leg,arg⟩ := g a m
      have free : τ.Live (tap a.arg) a.pad :=
        Knows.mk' (fun _ b => Based.exact_iff.mpr ((Based.exact_iff.mp b).pad leg))
          (τ.may_pad (g.charts.mono fun _ l => l m))
      let c' := c.filter fun p => p.level ≤ a.n
      have u : Uses c' a.arg := arg.level fun _ t l => Finset.mem_filter.mpr ⟨t,l⟩
      refine free.trans (live_uses u fun p m' => ?_)
      obtain ⟨t,l⟩ := Finset.mem_filter.mp m'
      exact ih p (Nat.lt_succ_of_le l) t

lemma live_on (τ : E.Trace) {F : Type} {f : E.Ω → F}
    (h : On s f) (d) : τ.Live (rootsTest s d) f := by
  obtain ⟨_,g,w,u⟩ := h
  exact live_uses u (τ.live_spot g w d)

lemma knows_based (τ : E.Trace) {A} (h : Based s A) (d) : τ.Knows A (rootsTest s d) := by
  induction A using Test.plain_induction with
  | zero => exact .zero
  | exact => exact (τ.live_on (Based.exact_iff.mp h) d).tap _
  | add _ _ i j =>
    obtain ⟨l,r⟩ := Based.add_iff.mp h
    exact (i l).add (j r)

lemma good_start {A} (h : Based s A) (l : rootsTest s 0 ≤ A.stamp 0) :
    (start s).Good A :=
  (good_roots s 0).transfer ((start s).knows_based h _) (.blind (by simpa))

lemma valid_start {T} (h : Based s T) (l : widen (rootsTest s 0) ≤ T.stamp 0) :
    (start s).Valid v T :=
  (good_roots s 0).contains ((start s).knows_based (Based.solid_iff.mpr h) _) (by simpa)

lemma good_feed (s : Finset E.Root) (t) :
    (start s).Good ((Chart.roots s).feed t) :=
  good_start (Chart.scoped_feed _ _).roots_based (by simp)

end Trace

@[simp] lemma rootsTest_empty (d) : rootsTest (E := E) ∅ d = 0 := by simp [rootsTest]
@[simp] lemma rootsTest_singleton (r : E.Root) (d) : rootsTest {r} d = tap r.sym d := by
  simp [rootsTest,tap]

lemma rootsTest_union [DecidableEq E.Root] {t} (g : Disjoint s t) (d) :
    rootsTest (s ∪ t) d = rootsTest s d + rootsTest t d := Finset.sum_union g

lemma rootsTest_insert [DecidableEq E.Root] {r} (m : r ∉ s) (d) :
    rootsTest (insert r s) d = tap r.sym d + rootsTest s d := Finset.sum_insert m

namespace Trace
lemma good_nil : (nil E).Good 0 := by simpa [nil] using good_roots (E := E) ∅ 0

lemma good_single (r : E.Root) (d) : (start {r}).Good (tap r.sym d) := by
  simpa using good_roots {r} d

lemma price_single (r : E.Root) (d) (v) :
    (start {r}).q v (widen (tap r.sym d)) = d * r.e := by
  simpa using price_roots {r} d v

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Enlarge -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Spectators and trace persistence. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace

/-- Extension preserves active roots and uniform discounts. -/
structure Extends (τ σ : E.Trace) : Prop where
  sub : τ.roots ⊆ σ.roots
  preserves {v X Y x} : τ.Discount v X Y x → σ.Discount v X Y x

variable {τ σ : E.Trace}

lemma Extends.refl : τ.Extends τ := ⟨fun _ m => m,id⟩
lemma Extends.trans {ρ} (h : τ.Extends σ) (j : σ.Extends ρ) : τ.Extends ρ :=
  ⟨h.sub.trans j.sub, fun l => j.preserves (h.preserves l)⟩

lemma Knows.persist {A B} (h : τ.Knows A B) (e : τ.Extends σ) : σ.Knows A B where
  based l := h.based (Set.Subset.trans e.sub l)
  free d v := e.preserves (h.free d v)

lemma May.persist {A B x} (h : τ.May A B x) (e : τ.Extends σ) : σ.May A B x :=
  fun v => e.preserves (h v)

/-- A general criterion: simulated prolog. -/
lemma Extends.of_prolog (f : Clock → Clock) (tf : Tendsto f σ.far τ.far)
    (u : ∀ κ, τ.origin (f κ) = σ.origin κ)
    (l : ∀ c κ, τ.prolog c (f κ) ≤ σ.prolog c κ)
    (sub : τ.roots ⊆ σ.roots) : τ.Extends σ where
  sub := sub
  preserves := by
    intro v X Y x h δ lt
    filter_upwards [h δ lt] with c g
    filter_upwards [tf.eventually g] with κ k
    intro T

    specialize k (T + widen (σ.prolog c κ))
    rw [← add_assoc, ← add_assoc Y T, add_comm (X + T), add_comm (Y + T),
      bill_eq,bill_eq,u] at k
    rw [bill_eq,bill_eq]
    have r := Test.widen_mono (P := E.port v) (l c κ)
    have a (Z : Test (E.port v) E.Ω) :
        c.q v (σ.origin κ) (widen (τ.prolog c (f κ)) + (widen (σ.prolog c κ) + Z)) =
          c.q v (σ.origin κ) (widen (σ.prolog c κ) + Z) :=
      le_antisymm
        (c.mono _ _ (Test.add_le.mpr ⟨r.trans Test.fst_le,le_rfl⟩))
        (c.mono _ _ Test.snd_le)
    rw [a,a] at k
    linarith only [k]

def tail (τ : E.Trace) (κ : Clock) : Clock := fun i => κ (τ.rows.length + i)

lemma tendsto_tail (τ : E.Trace) : Tendsto τ.tail τ.far (fast 2) := by
  unfold tail far
  induction τ.rows.length with
  | zero => simp only [Nat.zero_add]; exact tendsto_id
  | succ n ih =>
    have rest : Tendsto Clock.rest (fast (n+2+1)) (fast (n+2)) := by
      intro S h
      exact fast.succ.mpr (.of_forall fun _ => h)
    refine (ih.comp rest).congr (fun κ => funext fun i => ?_)
    exact congrArg κ (show n+i+1 = n.succ+i by omega)

variable {s : Finset E.Root}

lemma extends_start (h : s ⊆ τ.roots) : (start s).Extends τ :=
  .of_prolog τ.tail τ.tendsto_tail (fun _ => rfl)
    (fun c κ => by rw [prolog,frozen_start,add_zero]; exact Test.fst_le) h

section
variable (τ : E.Trace) (s : Finset E.Root)

lemma roots_enlarge [DecidableEq E.Root] : (τ.enlarge s).roots = τ.roots ∪ s := by
  ext; simp [enlarge]

@[simp] lemma mem_roots_enlarge (r) :
    r ∈ (τ.enlarge s).roots ↔ r ∈ τ.roots ∨ r ∈ s := by simp [enlarge]
@[simp] lemma rows_enlarge : (τ.enlarge s).rows = τ.rows := rfl
@[simp] lemma earned_enlarge : (τ.enlarge s).earned = τ.earned := rfl
@[simp] lemma enlarge_empty : τ.enlarge ∅ = τ := by cases τ; simp [enlarge, Finset.union_empty]

lemma left_sub : τ.roots ⊆ (τ.enlarge s).roots := by simp [enlarge, Finset.subset_union_left]
lemma right_sub : s ⊆ (τ.enlarge s).roots := by simp [enlarge, Finset.subset_union_right]

lemma extends_left : τ.Extends (τ.enlarge s) :=
  .of_prolog id tendsto_id (fun _ => rfl) (fun _ _ => le_rfl) (left_sub ..)

lemma extends_right : (start s).Extends (τ.enlarge s) := extends_start (right_sub ..)

end

lemma ext (r : τ.roots = σ.roots) (l : τ.rows = σ.rows)
    (e : τ.earned = σ.earned) : τ = σ := by cases τ; cases σ; congr

lemma enlarge_eq (r : s ⊆ τ.roots) : τ.enlarge s = τ := by
  classical
  exact ext (by rw [roots_enlarge,Finset.union_eq_left.mpr r]) rfl rfl

lemma enlarge_union [DecidableEq E.Root] (τ : E.Trace) (s t) :
    τ.enlarge (s ∪ t) = (τ.enlarge s).enlarge t :=
  ext (by simp [roots_enlarge,Finset.union_assoc]) rfl rfl

lemma enlarge_comm (τ : E.Trace) (s t) :
    (τ.enlarge s).enlarge t = (τ.enlarge t).enlarge s := by
  classical
  rw [← enlarge_union, ← enlarge_union, Finset.union_comm]

lemma start_enlarge [DecidableEq E.Root] (s t : Finset E.Root) :
    (start s).enlarge t = start (s ∪ t) :=
  ext (by rw [roots_enlarge,roots_start,roots_start]) rfl rfl

lemma Supported.enlarge (h : τ.Supported) (s) : (τ.enlarge s).Supported :=
  fun _ m => (h _ m).mono (τ.left_sub s)

variable {c d : E.Chart} {v : E.Mode} {X Y : Test (E.port v) E.Ω} {A B : Exact E.Ω}

lemma bill_union [DecidableEq E.Spot] (g : Disjoint τ.roots s)
    (l : τ.Holds c) (r : d.Sound) (dis : Disjoint c d) (h : Scoped c X) (k : Scoped d Y) (κ) :
    (τ.enlarge s).bill (c ∪ d) v (X+Y) κ =
      τ.bill c v X κ + (start s).bill d v Y (τ.tail κ) := by
  classical
  have f : (τ.enlarge s).fee κ = τ.fee κ + τ.w κ * ∑ r ∈ s, r.e := by
    unfold fee
    rw [roots_enlarge, rows_enlarge, Finset.sum_union g, mul_add, add_right_comm]; rfl
  rw [bill_start, bill, bill, f, ← add_assoc]
  change (Chart.inc _ v (τ.w κ) (τ.z κ) (widen (τ.frozen κ) + X + Y) - _) +
    τ.credit v = _ + (d.inc v (τ.w κ) (τ.z κ) _ - τ.w κ * _)
  rw [Chart.union_inc dis l.sound r _ _ _ ((Scoped.widen_iff.mpr (l.frozen κ)).add h) k]
  ring

lemma Limit.enlarge {x y} (l : τ.Limit v X x) (r : (start s).Limit v Y y)
    (t : τ.Supported) (g : Disjoint τ.roots s) (h : Based τ.roots X) (k : Based s Y) :
    (τ.enlarge s).Limit v (X+Y) (x+y) := by
  classical
  obtain ⟨c,⟨_,cw⟩,hc,xc⟩ :=
    (eventually_canvas.and ((t.canvas (Set.Subset.refl _)).and h.canvas)).exists
  obtain ⟨d,⟨rd,dw⟩,yd⟩ := (eventually_canvas.and k.canvas).exists
  have dis := hc.sound.disjoint rd cw dw (Finset.disjoint_coe.mpr g)
  have hu : (τ.enlarge s).Holds (c ∪ d) :=
    ⟨hc.sound.union rd, fun _ m => (hc.rows _ m).mono Finset.subset_union_left⟩
  have hd : (start s).Holds d := ⟨rd,by simp⟩
  rw [hu.limit_iff ((xc.mono Finset.subset_union_left).add (yd.mono Finset.subset_union_right))]
  exact (((hc.limit_iff xc).mp l).add
    (((hd.limit_iff yd).mp r).comp τ.tendsto_tail)).congr
      fun _ => (bill_union g hc rd dis xc yd _).symm

lemma Valid.enlarge (l : τ.Valid v X) (r : (start s).Valid v Y) (g : Disjoint τ.roots s) :
    (τ.enlarge s).Valid v (X+Y) where
  supported := l.supported.enlarge _
  based := (l.based.mono (left_sub ..)).add (r.based.mono (right_sub ..))
  base := by
    rw [Test.add_stamp]
    simpa using l.base.enlarge r.base l.supported g (l.stamp 0).based (r.stamp 0).based
  solid := by
    rw [Test.add_solid,Test.add_stamp]
    simpa using l.solid.enlarge r.solid l.supported g (l.solid_valid.stamp 0).based
      (r.solid_valid.stamp 0).based

lemma Valid.enlarge_q (l : τ.Valid v X) (r : (start s).Valid v Y) (g : Disjoint τ.roots s) :
    (τ.enlarge s).q v (X+Y) = τ.q v X + (start s).q v Y :=
  (l.limit.enlarge r.limit l.supported g l.based r.based).q_eq

lemma good_iff : τ.Good A ↔ ∀ v, τ.Valid v (widen A) := by
  refine ⟨Good.valid, fun h => ?_⟩
  have c : τ.Valid none A := by simpa using h none
  exact ⟨c.supported,c.based,fun v => by simpa using (h v).base⟩

lemma Good.enlarge (l : τ.Good A) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).Good (A+B) :=
  good_iff.mpr fun v => by rw [map_add]; exact (l.valid v).enlarge (r.valid v) g

lemma Good.enlarge_p (l : τ.Good A) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).p (A+B) = τ.p A + (start s).p B :=
  l.cold.enlarge_q r.cold g

lemma Valid.spectate (l : τ.Valid v X) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).q v (X + widen (B.stamp 0)) = τ.q v X := by
  rw [l.enlarge_q ((r.stamp 0).valid _) g,r.at_zero,add_zero]

lemma Good.zero (l : τ.Good A) : τ.p (A.stamp 0) = 0 := l.cold.at_zero

lemma Good.spectate (l : τ.Good A) (r : (start s).Good B) (g : Disjoint τ.roots s) :
    (τ.enlarge s).p (A + B.stamp 0) = τ.p A := by
  rw [l.enlarge_p (r.stamp 0) g,r.zero,add_zero]

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Roster -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Assigning roots to a raw product context. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

/-- Physical deployment of an arbitrary ordinary price context. -/
abbrev Roster (E : Env) (c : Ctx E.flow) := E.Batch (Kit.item c)

namespace Roster

variable {c : Ctx E.flow} (x : E.Roster c)

/-- Root chart. -/
abbrev chart := Chart.roots x.roots

/-- Vector of allocated symbols assembled in context form. -/
def vec := c.symbols.symm ∘ x.sym

@[simp] lemma sym_vec (i) : c.sym i ∘ x.vec = (x.seat i).sym :=
  funext fun ω => congrFun (c.symbols.apply_symm_apply (x.sym ω)) i

lemma uses_vec : Uses x.chart x.vec := x.uses.map _
lemma on_vec : On x.roots x.vec := x.on_roots.map _

/-- Context desk i placed at this spot of the chart. -/
def idx : c.I ≃ x.chart.ctx.I :=
  Equiv.ofBijective (fun i => ⟨Spot.root (x.root i),Chart.mem_roots.mpr (x.mem i)⟩)
    (by
      constructor
      · exact fun _ _ e => x.inj (Spot.root.inj (congrArg Subtype.val e))
      · rintro ⟨p,m⟩
        obtain ⟨r,l,rfl⟩ := Finset.mem_map.mp m
        change r ∈ (x.roots : Set E.Root) at l
        rw [Batch.coe_roots] at l
        obtain ⟨i,rfl⟩ := l
        exact ⟨i,rfl⟩)

def symEq : x.chart.ctx.Ω ≃ c.Ω :=
  ((Equiv.piCongrLeft (fun p : x.chart.ctx.I => p.val.Sym) x.idx).symm.trans
    (Equiv.piCongrRight (fun i => (x.seat i).read))).trans c.symbols.symm

lemma symEq_sym (i : c.I) (ω) :
    c.sym i (x.symEq ω) = (x.seat i).read (x.chart.ctx.sym (x.idx i) ω) := by
  exact congrFun (c.symbols.apply_symm_apply (fun j => (x.seat j).read (x.chart.ctx.sym (x.idx j) ω))) i

lemma vec_emb : x.vec ∘ x.chart.emb = x.symEq := by
  funext ω
  apply c.symbols.injective
  funext i
  change (c.sym i ∘ x.vec) _ = c.sym i _
  rw [symEq_sym,sym_vec]
  exact congrArg _ (Chart.emb_at (x.idx i).2 ω)

lemma vec_surjective : Function.Surjective x.vec :=
  Function.Surjective.of_comp (by rw [x.vec_emb]; exact x.symEq.surjective)

abbrev backing (i) :
    (Kit.item x.chart.ctx (x.idx i)).Ω ≃ (Kit.item c i).Ω := (E.code _).back

def labEq : Kit.labels x.chart.ctx ≃ Kit.labels c :=
  (Equiv.piCongrLeft (fun p => (Kit.item x.chart.ctx p).Ω) x.idx).symm.trans
    (Equiv.piCongrRight x.backing)

open Config

/-- Reindexing proof à la DeskTheory.Symmetry, with seat isos. -/
lemma iso (s) :
    (Kit.rig x.chart.ctx s).Iso (Kit.rig c (s ∘ x.idx)) x.symEq x.labEq where
  port := by
    funext r
    apply c.symbols.injective
    funext i
    change c.sym i (x.symEq _) = c.sym i ((Kit.rig _ _).port _)
    rw [symEq_sym,Kit.rig_sym,Kit.rig_sym]
    exact (x.seat i).iso.comm _

  shot κ := by
    rw [Kit.rig_shot,Kit.rig_shot,map_sum]
    symm
    apply Fintype.sum_equiv x.idx
    intro i
    have q : (Kit.item x.chart.ctx (x.idx i)).reel.Iso
        (Kit.item c i).reel (x.seat i).read (x.backing i) := (x.seat i).iso
    rw [q.shot, ← Shot.pull_shift, Shot.pull_pull, Shot.pull_pull]
    rfl

lemma atQ (v : E.Mode) (s : E.Spot → ℝ) (T : Test (E.port v) c.Ω) :
    x.chart.atQ v s (T.pull x.vec) =
      c.Q v (fun i => E.D * s (x.idx i).val) (T.dil E.D) / E.Z := by
  rw [Chart.atQ,Test.pull_dil,Test.pull_pull,vec_emb,Kit.Q_eq,Kit.Q_eq]
  refine congrArg (· / E.Z) ?_
  exact Lab.pay_iso _ (x.iso _) (Kit.rig_run c _) _

lemma chart_q (v : E.Mode) (u : ℝ) (T : Test (E.port v) c.Ω) :
    x.chart.q v u (T.pull x.vec) =
      c.Q v (fun _ => E.D * u) (T.dil E.D) / E.Z :=
  atQ x v (fun _ => u) T

lemma feed_le_reveals (t : E.Spot → ℝ) (s : c.I → ℝ)
    (e : ∀ i, t (x.idx i).val = s i) {P : Flow.Ports} :
    widen (J := P) (x.chart.feed t) ≤ (c.reveals s).pull x.vec := by
  rw [Chart.feed,map_sum,Test.sum_le]
  suffices j : ∀ p : x.chart.ctx.I,
      Test.exact (t p.val) p.val.sym ≤ (c.reveals (P := P) s).pull x.vec by
    intro p m
    rw [widen_exact]
    exact j ⟨p,m⟩
  intro p
  obtain ⟨i,rfl⟩ := x.idx.surjective p
  rw [e]
  refine le_trans ?_ (Test.pull_mono (c.exact_sym_le s i) x.vec)
  rw [Test.exact_pull,sym_vec]
  exact Test.exact_le.mpr fun _ _ a => (x.seat i).read.injective (a.eq le_rfl)

lemma feed_value (t : E.Spot → ℝ) :
    ∑ p ∈ x.chart, t p * p.e =
      ∑ i, t (x.idx i).val * E.rate (Kit.item c i) := by
  rw [← Finset.sum_attach]
  symm
  refine Fintype.sum_equiv x.idx _ _ fun i => ?_
  exact congrArg (_ * ·) (x.seat i).e.symm

lemma exists_feed (s : c.I → ℝ) :
    ∃ t : E.Spot → ℝ, ∀ i, t (x.idx i).val = s i := by
  let f (i) := (x.idx i).val
  have h : Function.Injective f := fun _ _ e => x.idx.injective (Subtype.ext e)
  exact ⟨Function.extend f s 0,fun _ => h.extend_apply ..⟩

end Roster

namespace Trace

variable {τ : E.Trace} {v : E.Mode} {X Y : Test (E.port v) E.Ω}

lemma Valid.q_congr (V : τ.Valid v X) (l : X ≤ Y) (r : Y ≤ X) :
    τ.q v X = τ.q v Y := by
  have W := V.equivalent (Test.stamp_mono _ r) (Test.stamp_mono _ l)
  exact le_antisymm (V.mono W l) (W.mono V r)

lemma Good.p_congr {A B} (g : τ.Good A) (l : A ≤ B) (r : B ≤ A) : τ.p A = τ.p B :=
  g.cold.q_congr l r

lemma start_feed {s : Finset E.Root} (h : Scoped (Chart.roots s) X)
    (t) (l : widen ((Chart.roots s).feed t) ≤ X) :
    (start s).Valid v X ∧
    (start s).q v X = (Chart.roots s).atQ v t X + ∑ p ∈ Chart.roots s, t p * p.e := by
  have V : (start s).Valid v X :=
    valid_start h.roots_based (by simpa using Test.stamp_mono 0 l)
  exact ⟨V, (V.q_congr Test.snd_le (Test.add_le.mpr ⟨l,le_rfl⟩)).trans (start_q h t)⟩

end Trace

namespace Roster
variable {c : Ctx E.flow} (x : E.Roster c)
open Trace

lemma start_raw (v : E.Mode) (s) {T : Test (E.port v) c.Ω} (h : c.reveals s ≤ T) :
    (start x.roots).Valid v (T.pull x.vec) ∧
    (start x.roots).q v (T.pull x.vec) =
      c.Q v (fun i => E.D * s i) (T.dil E.D) / E.Z + ∑ i, s i * E.rate (Kit.item c i) := by
  obtain ⟨t,e⟩ := x.exists_feed s
  obtain ⟨V,q⟩ := start_feed (Scoped.pull x.uses_vec T) t
    ((x.feed_le_reveals t s e).trans (Test.pull_mono h x.vec))
  refine ⟨V,q.trans ?_⟩
  rw [x.atQ,x.feed_value]
  simp only [e]

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k

lemma start_price (v : E.Mode) (s) (T : Test (E.port v) c.Ω) :
    (start x.roots).q v ((c.reveals s + T).pull x.vec) =
      c.Q v (fun i => E.D * s i) (T.dil E.D) / E.Z + ∑ i, s i * E.rate (Kit.item c i) := by
  rw [(x.start_raw v s Test.fst_le).2, Test.add_dil,
    show (c.reveals (P := E.port v) s).dil E.D = c.reveals (fun i => E.D * s i) by
      simp [Flow.Ctx.reveals], add_comm (c.reveals _), c.Q_add_eq _ _ Test.snd_le]

lemma feed_vec (d) : rootsTest x.roots d ≤ tap x.vec d := by
  have h : c.reveals (fun _ => d) ≤ Test.exact d (P := plain) (@id c.Ω) :=
    Test.sum_le.mpr fun _ _ => Test.exact_le.mpr fun _ _ a => congrArg _ (a.eq le_rfl)
  simpa [tap] using (x.feed_le_reveals (fun _ => d) _ (fun _ => rfl)).trans (Test.pull_mono h _)

lemma good_vec (d) : (start x.roots).Good (tap x.vec d) :=
  good_start (Based.exact_iff.mpr x.on_vec) (x.feed_vec _)

lemma starts_zero (v : E.Mode) (T : Test (E.port v) c.Ω) :
    (start x.roots).q v (Test.exact 0 x.vec + T.pull x.vec) =
      c.Q v 0 (T.dil E.D) / E.Z := by
  let Y : Test (E.port v) c.Ω := Test.exact 0 id
  have l : c.reveals 0 ≤ Y :=
    Test.sum_le.mpr fun _ _ => Test.exact_le.mpr fun _ _ a => congrArg _ (a.eq le_rfl)
  have q := (x.start_raw v 0 (T := Y + T) (l.trans Test.fst_le)).2
  have z : c.Q v 0 (Y + T.dil E.D) = c.Q v 0 (T.dil E.D) := by
    rw [add_comm]
    exact c.Q_add_eq _ _ ((c.exact_id_le_reveals (fun _ => le_rfl)).trans Test.snd_le)
  simpa [Y,z,show (fun _ : c.I => (0:ℝ)) = 0 from rfl] using q

lemma H_start {F : Type} (f : c.Ω → F) :
    (start x.roots).H (tap x.vec) (f ∘ x.vec) = c.ent f * (E.D / E.Z) := by
  refine (x.starts_zero none (.exact 1 f)).trans ?_
  have e : c.Q none 0 ((Test.exact 1 f).dil E.D) = E.D * c.ent f := by
    simpa only [smul_zero,Test.dil,Flow.Ctx.ent] using Kit.cold_scale c 0 (.exact 1 f) E.D_pos.le
  rw [e]; ring

end Roster
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Gain -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Gap stabilization and transaction earnings. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k

lemma manifest_fee (E : Env) {F : Type} [Finite F] [Nonempty F] (X : Exact F) :
    E.C.fees.total (manifest E.S E.K X) = 0 := by
  induction X using Test.plain_induction with
  | zero => rw [map_zero]; rfl
  | exact => rw [manifest_exact]; rfl
  | add _ _ i j => rw [map_add,fees_add,i,j,add_zero]

namespace Chart

variable (c : E.Chart)

abbrev reel := Kit.rig c.ctx 0

lemma reel_ready : c.reel.Ready := Kit.rig_ready _

def manifestAt (u) (X : Exact E.Ω) :=
  manifest E.S E.K (((X.dil E.D).pull c.emb).shift (-(E.D * u)))

lemma up (v : E.Mode) (u) (X : Exact E.Ω) :
    c.q v u (widen X) =
      c.reel.up (flavor v) (c.manifestAt u X) / E.Z := by
  rw [q,Test.widen_dil,Test.widen_pull,
    ← c.ctx.Q_shift _ _ _ (-(E.D * u)),
    show (fun _ : c.ctx.I => E.D*u + -(E.D*u)) = 0 from funext fun _ => add_neg_cancel _,
    Test.widen_shift,Kit.Q_widen]
  rfl

lemma cold (u) (X : Exact E.Ω) :
    c.q none u X = c.reel.price .cold (c.manifestAt u X) / E.Z := by
  simpa [flavor, c.reel_ready.roll.up_cold] using c.up none u X

lemma bounded (v : E.Mode) : ∃ b, ∀ u X, c.q none u X - c.q v u (widen X) ≤ b := by
  refine ⟨(Fintype.card (Arch E.K) * E.C.fees.total (c.reel.shot 0).cfg +
    c.reel.price (flavor v) 0) / E.Z, fun u X => ?_⟩
  have g : (c.manifestAt u X).Good := good_manifest _ _ _
  have i := c.reel_ready.roll.lower (flavor v) g
  have no : E.C.fees.total (Config.pull c.reel.port (c.manifestAt u X)) = 0 := by
    rw [manifestAt, ← manifest_pull, manifest_fee]
  rw [Reel.trial_cfg, fees_add, no, add_zero] at i
  rw [cold,up,← sub_div,Reel.up]
  exact div_le_div_of_nonneg_right (by linarith only [i]) E.Z_pos.le

end Chart

namespace Trace
variable {τ : E.Trace} {A : Exact E.Ω} {v : E.Mode}

lemma Good.gap_zero (g : τ.Good A) (v) : τ.gap (A.stamp 0) v = 0 := by
  rw [gap,g.zero,g.at_zero,sub_self]

lemma Good.gap_grows (g : τ.Good A) (v) :
    MonotoneOn (fun s => τ.gap (A.dil s) v) (Set.Ici 0) := by
  intro a ha b hb l
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le l
  have i := ((g.dil (a+t)).valid (some v)).stitch
    ((g.dil a).valid _) ((g.dil t).cold) (Test.stitch_widen_dil ..)
  unfold gap
  dsimp only
  rw [g.scale ha,g.scale hb,add_mul]
  rw [g.scale ht] at i
  linarith only [i]

lemma Good.gap_bounded (g : τ.Good A) (v) :
    ∃ b, ∀ s, τ.gap (A.dil s) v ≤ b := by
  obtain ⟨c,r,m⟩ := (g.supported.charts.and g.based.charts).exists
  obtain ⟨b,h⟩ := c.bounded (some v)
  refine ⟨b - τ.earned v, fun s => ?_⟩
  have u : Scoped c (A.dil s) := Scoped.dil_iff.mpr m
  refine le_of_tendsto (((g.dil s).cold.tendsto r u).sub
    (((g.dil s).valid (some v)).tendsto r (Scoped.widen_iff.mpr u))) ?_
  refine .of_forall fun κ => ?_
  rw [bill_cold, bill_eq, ← map_add,credit_some]
  linarith only [h (τ.origin κ) (τ.prolog c κ + A.dil s)]

lemma Good.gap_nonneg (g : τ.Good A) (v) : 0 ≤ τ.gap A v := by
  simpa [g.gap_zero] using g.gap_grows v (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one

lemma Good.cold_bound (g : τ.Good A) (v) : τ.q v (widen A) ≤ τ.p A := by
  cases v
  · simp [p]
  · exact sub_nonneg.mp (g.gap_nonneg _)

lemma Good.gain_limit (g : τ.Good A) (v) :
    Tendsto (fun s => τ.gap (A.dil s) v) atTop (𝓝 (τ.gain A v)) := by
  let f (s) := τ.gap (A.dil (max 0 s)) v
  have m : Monotone f := fun _ _ l =>
    g.gap_grows v (Set.mem_Ici.mpr (le_max_left ..)) (Set.mem_Ici.mpr (le_max_left ..)) (max_le_max le_rfl l)
  have bd : BddAbove (Set.range f) := by
    obtain ⟨b,h⟩ := g.gap_bounded v
    exact ⟨b, Set.forall_mem_range.mpr (fun _ => h _)⟩
  have l : Tendsto (fun s => τ.gap (A.dil s) v) atTop (𝓝 (⨆ s, f s)) := by
    apply (tendsto_atTop_ciSup m bd).congr'
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp [f,max_eq_right hs]
  rwa [gain,l.limUnder_eq]

lemma Good.le_gain (g : τ.Good A) (v) {r : ℝ} (h : 0 ≤ r) :
    τ.gap (A.dil r) v ≤ τ.gain A v :=
  ge_of_tendsto (g.gain_limit v) ((eventually_ge_atTop r).mono fun _ l =>
    g.gap_grows v h (h.trans l) l)

lemma Good.gain_nonneg (g : τ.Good A) (v) : 0 ≤ τ.gain A v := by
  simpa [g.gap_zero] using g.le_gain v le_rfl

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Step -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Transactions. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace

variable {τ : E.Trace} {A B : Exact E.Ω} {v : E.Mode}

/-- Ready to freeze A, keeping B. -/
def Ready (τ : E.Trace) (A B : Exact E.Ω) : Prop := τ.Good (A+B)

def order (A B : Exact E.Ω) := A + B.stamp 0

def charge (τ : E.Trace) (A B : Exact E.Ω) := τ.p (order A B)

def bonus (τ : E.Trace) (A B : Exact E.Ω) : E.Mode → ℝ
  | none => 0
  | some v => τ.gain (order A B) v

lemma Ready.order (r : τ.Ready A B) : τ.Good (Trace.order A B) :=
  Good.transfer r (.blind (by simp [Trace.order])) (.blind (by simp [Trace.order]))

section
variable (τ : E.Trace) (A B : Exact E.Ω)

@[simp] lemma roots_step : (τ.step A B).roots = τ.roots := rfl
@[simp] lemma rows_step :
    (τ.step A B).rows = ⟨A,τ.charge A B⟩ :: τ.rows := rfl

lemma far_step : (τ.step A B).far = fast (τ.n+1) := rfl

@[simp] lemma bonus_none : τ.bonus A B none = 0 := rfl

lemma earned_step (v) :
    (τ.step A B).earned v = τ.earned v + τ.gain (order A B) v := rfl

lemma credit_step (v) :
    (τ.step A B).credit v = τ.credit v + τ.bonus A B v := by
  cases v <;> simp [bonus,earned_step]

lemma prolog_step (c κ) :
    (τ.step A B).prolog c κ = τ.prolog c κ.rest + A.dil κ.now := by
  rw [prolog,prolog,add_assoc]
  rfl

lemma offset_step (c κ) :
    (τ.step A B).offset c κ = τ.offset c κ.rest + κ.now * τ.charge A B := by
  unfold offset fee
  rw [add_assoc,add_assoc]
  rfl

lemma bill_step (c v T s κ) :
    (τ.step A B).bill c v T (Clock.cons s κ) =
      τ.bill c v (widen (A.dil s) + T) κ - s * τ.charge A B + τ.bonus A B v := by
  rw [bill_eq,bill_eq,prolog_step,offset_step,credit_step,Clock.rest_cons,Clock.now_cons,
    map_add,add_assoc,
    show (τ.step A B).origin (Clock.cons s κ) = τ.origin κ from rfl]
  ring

lemma extends_step : τ.Extends (τ.step A B) :=
  .of_prolog Clock.rest (fun _ h => fast.succ.mpr (.of_forall fun _ => h))
    (fun _ => rfl) (fun _ _ => by rw [prolog_step]; exact Test.fst_le)
    (Finset.Subset.refl _)

end

lemma Ready.zero_limit (r : τ.Ready A B) (v) : Tendsto
    (fun s => τ.q v (widen ((Trace.order A B).dil s)) - s * τ.charge A B + τ.bonus A B v)
    atTop (𝓝 0) := by
  cases v with
  | none =>
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
    dsimp only
    rw [bonus_none,add_zero,Test.widen_plain,charge,← r.order.scale hs]
    exact (sub_self _).symm

  | some v =>
    have t := (r.order.gain_limit v).const_sub (τ.gain (Trace.order A B) v)
    rw [sub_self] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [gap,r.order.scale hs,charge,bonus]
    ring

lemma Ready.after (r : τ.Ready A B) : (τ.step A B).Good B where
  supported := by
    intro a m
    rcases List.mem_cons.mp m with e|m
    · subst a
      exact (Based.add_iff.mp r.based).1
    · exact r.supported _ m
  based := (Based.add_iff.mp r.based).2
  base v := by
    filter_upwards [r.supported.charts,r.order.based.charts] with c h b
    apply fast.limit_succ _ (r.zero_limit v)
    refine .of_forall fun s => ?_
    have k := ((r.order.dil s).valid v).tendsto h
      (Scoped.widen_iff.mpr (Scoped.dil_iff.mpr b))
    refine ((k.sub_const _).add_const _).congr fun κ => ?_
    rw [bill_step, ← map_add]
    simp only [Trace.order,Test.add_dil,Test.stamp_dil,mul_zero]

lemma Ready.earned_le (r : τ.Ready A B) (v) :
    τ.earned v ≤ (τ.step A B).earned v :=
  le_add_of_nonneg_right (r.order.gain_nonneg _)

/-- Peel back to one chosen scale. Only need post-step validity and pre-step bid. -/
lemma Bid.peel {T : Test (E.port v) E.Ω} {s x}
    (h : τ.Bid v (widen (A.dil s) + T) x) (V : (τ.step A B).Valid v T) :
    (τ.step A B).q v T ≤ x - s * τ.charge A B + τ.bonus A B v := by
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨c,p,g,u⟩ :=
    ((h (x+ε) (lt_add_of_pos_right _ pos)).and (V.supported.charts.and V.based.charts)).exists
  obtain ⟨κ,m⟩ := p.exists
  refine (V.le_bill g u (Clock.cons s κ)).trans ?_
  rw [bill_step]
  linarith only [m]

lemma Bid.peel_cold {T : Exact E.Ω} {s x}
    (h : τ.Bid none (A.dil s + T) x) (V : (τ.step A B).Good T) :
    (τ.step A B).p T ≤ x - s * τ.charge A B := by
  have k : τ.Bid none (widen (A.dil s) + T) x := by simpa
  simpa using k.peel V.cold

lemma may_after {C} (h : ∀ᶠ s in atTop, C ≤ A.dil s) :
    (τ.step A B).May C 0 :=
  .prefetch _ (.of_forall fun _ => fast.succ.mpr (h.mono fun _ k => .of_forall fun _ => by
    rw [add_zero,prolog_step]; exact k.trans Test.snd_le))

lemma public_zero {F : Type} {f : E.Ω → F} (h : tap f ≤ A) :
    (τ.step A B).May (tap f) 0 :=
  may_after ((eventually_ge_atTop 0).mono fun _ l => by simpa [tap] using Test.dil_mono _ l h)

/-- Positively frozen reads become public. -/
lemma Ready.publish (r : τ.Ready A B) {F : Type} {f : E.Ω → F} {d : ℝ}
    (h : tap f d ≤ A) (pos : 0 < d) :
    (τ.step A B).Live 0 f := by
  have a := ((Based.add_iff.mp r.based).1.down h)
  refine Knows.mk' (fun l _ => Based.exact_iff.mpr ((Based.exact_iff.mp a).mono l)) ?_
  intro e
  apply may_after
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (e/d)] with s hs l
  exact (Test.exact_mono ((div_le_iff₀ pos).mp l)).trans (Test.dil_mono _ hs h)

variable {C : Exact E.Ω} {s : Finset E.Root}

lemma Ready.enlarge (r : τ.Ready A B) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).Ready A (B+C) := by
  rw [Ready,← add_assoc]
  exact Good.enlarge r h g

lemma Good.spectate_gain (r : τ.Good A) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).gain (A + C.stamp 0) = τ.gain A := by
  funext v
  refine congrArg (limUnder atTop) (funext fun t => ?_)
  simp only [Test.add_dil,Test.stamp_dil,mul_zero,gap,map_add,
    (r.dil _).spectate h g, ((r.dil _).valid _).spectate h g]

lemma Ready.charge_enlarge (r : τ.Ready A B) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).charge A (B+C) = τ.charge A B := by
  rw [charge,Trace.order,Test.add_stamp,← add_assoc]
  exact r.order.spectate h g

lemma Ready.step_enlarge (r : τ.Ready A B) (h : (start s).Good C) (g : Disjoint τ.roots s) :
    (τ.enlarge s).step A (B+C) = (τ.step A B).enlarge s := by
  apply ext
  · rfl
  · simp [r.charge_enlarge h g]
  · funext v
    rw [earned_step,earned_enlarge,earned_enlarge,earned_step,
      show Trace.order A (B+C) = Trace.order A B + C.stamp 0 by simp [Trace.order,add_assoc],
      r.order.spectate_gain h g]

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end

/- OAI_NumberTheory_EllipticRank_LEX_Entropy -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Live entropy calculus. -/

section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace
variable {τ : E.Trace} {A B : Exact E.Ω} {F G : Type} {f : E.Ω → F} {h : E.Ω → G}
  {v : E.Mode} {T U : Test (E.port v) E.Ω}

namespace Good

lemma read (g : τ.Good A) (l : τ.Live A f) (d) :
    τ.Good (A.stamp 0 + Env.tap f d) :=
  (g.stamp 0).tap (Knows.stamp_r.mpr l) d

lemma H_at (g : τ.Good A) (l : τ.Live A f) {d} (p : 0 ≤ d) :
    τ.p (A.stamp 0 + Env.tap f d) = d * τ.H A f := by
  simpa [Env.tap,H] using (g.read l 1).scale p

lemma H_bid (g : τ.Good A) (l : τ.Live A f) :
    τ.Bid none (A.stamp 0 + Env.tap f 1) (τ.H A f) :=
  (g.read l 1).bid

lemma H_bid_at (g : τ.Good A) (l : τ.Live A f) {d} (p : 0 ≤ d) :
    τ.Bid none (A.stamp 0 + Env.tap f d) (d * τ.H A f) := by
  rw [← g.H_at l p]; exact (g.read l _).bid

lemma H_nn (g : τ.Good A) (l : τ.Live A f) : 0 ≤ τ.H A f :=
  g.zero.ge.trans ((g.stamp 0).cold.mono (g.read l 1).cold Test.fst_le)

end Good

variable {x y : ℝ}

lemma Bid.boundH (b : τ.Bid none (A.stamp 0 + tap f 1) x)
    (g : τ.Good A) (l : τ.Live A f) : τ.H A f ≤ x :=
  b.cold (g.read l _)

lemma Bid.furnish (b : τ.Bid none B y)
    (r : A.stamp 0 ≤ B) {C} (k : τ.Knows C A) :
    τ.Bid none (B + C.stamp 0) y :=
  b.free (k.may _) r

lemma Bid.preserve (b : τ.Bid v T x) (c : τ.Bid none B y)
    (r : A.stamp 0 ≤ B) (k : τ.Knows T.solid A) (s : T.Stitch B U) :
    τ.Bid v (T+U) (x+y) := by
  refine b.stitch (c.furnish r k) (.add ?_ (s.up le_rfl Test.fst_le))
  have i : T.Stitch (T.solid.stamp 0) T := by simpa using T.stitch_dil 1 0
  exact i.up le_rfl Test.snd_le

lemma Bid.extend (b : τ.Bid v T x) (k : τ.Knows T.solid A)
    (g : τ.Good A) (l : τ.Live A f) {a} (r : Test.exact a f ≤ T)
    (d : ℝ) (p : a ≤ d) :
    τ.Bid v (T + .exact d f) (x + (d-a)*τ.H A f) :=
  b.preserve (g.H_bid_at l (sub_nonneg.mpr p)) Test.fst_le k
    (.tap _ _ r Test.snd_le (by linarith only))

lemma Bid.extendOne (b : τ.Bid v T x) (k : τ.Knows T.solid A)
    (g : τ.Good A) (l : τ.Live A f) (r : Test.exact 0 f ≤ T) :
    τ.Bid v (T + .exact 1 f) (x + τ.H A f) := by
  simpa using b.extend k g l r 1 zero_le_one

lemma Bid.addH (b : τ.Bid v T x) (k : τ.Knows T.solid A)
    (g : τ.Good A) (l : τ.Live A f) (r : widen (A.stamp 0) ≤ T) :
    τ.Bid v (T + .exact 1 f) (x + τ.H A f) := by
  have i := b.freeW (l.at_depth 0) r
  rw [show widen (J := E.port v) (tap f) = .exact 0 f from rfl] at i
  refine (i.extendOne ?_ g l Test.snd_le).down (add_le_add Test.fst_le le_rfl)
  rw [Test.add_solid]
  exact k.add l

lemma Good.H_compare (g : τ.Good A) (l : τ.Live A f) (m : τ.Live A h)
    (k : τ.May (Env.tap f 1) (A.stamp 0 + Env.tap h 1) y) :
    τ.H A f ≤ τ.H A h + y :=
  (((g.H_bid m).use k le_rfl).down (add_le_add Test.fst_le le_rfl)).boundH g l

lemma Good.H_mono (g : τ.Good A) (l : τ.Live A f)
    (j : ∀ x y, f x = f y → h x = h y) :
    τ.H A h ≤ τ.H A f :=
  ((g.H_bid l).down (add_le_add le_rfl
    (Test.exact_le.mpr fun _ _ a => j _ _ (a.eq le_rfl)))).boundH g (l.of j)

lemma Good.H_frame (g : τ.Good A) (j : τ.Good B) (l : τ.Live B f)
    (k : τ.Knows B A) : τ.H B f ≤ τ.H A f :=
  (((g.H_bid (l.trans k)).furnish Test.fst_le k).down
    (Test.add_le.mpr ⟨Test.snd_le,Test.snd_le.trans Test.fst_le⟩)).boundH j l

lemma Good.H_pair (g : τ.Good A) (l : τ.Live A f) (m : τ.Live A h) :
    τ.H A (fun ω => (f ω,h ω)) ≤ τ.H A f + τ.H A h := by
  have i := g.H_bid l
  have k := Knows.add (A := A.stamp 0) (Knows.stamp_l.mpr .refl) (l.tap 1)
  have j := i.addH (by simpa using k) g m (by rw [Test.widen_plain]; exact Test.fst_le)
  refine (j.down ?_).boundH g (l.pair m)
  exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,Test.exact_le.mpr fun _ _ a =>
    Prod.ext (a.eq (Test.snd_le.trans Test.fst_le)) (a.eq Test.snd_le)⟩

lemma Good.H_cap (g : τ.Good A) (l : τ.Live A f)
    (h : τ.May (Env.tap f 1) (A.stamp 0) x) : τ.H A f ≤ x := by
  have i : τ.Bid none (A.stamp 0) 0 := by
    simpa only [g.zero] using (g.stamp 0).bid
  simpa using (i.use h le_rfl).boundH g l

lemma Good.H_zero (g : τ.Good A) (c : ∀ x y, f x = f y) : τ.H A f = 0 :=
  let l : τ.Live A f := .le (Test.exact_le.mpr fun _ _ _ => c _ _)
  le_antisymm (g.H_cap l (.le (Test.exact_le.mpr fun _ _ _ => c _ _))) (g.H_nn l)

variable {ι : Type} {F' : ι → Type}

lemma Good.bundle (g : τ.Good A) {s : Finset ι}
    {f : ∀ i, E.Ω → F' i} (l : ∀ i ∈ s, τ.Live A (f i)) :
    τ.Bid none (A.stamp 0 + ∑ i ∈ s, Env.tap (f i) 1) (∑ i ∈ s, τ.H A (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [g.zero] using (g.stamp 0).bid
  | @insert i s n ih =>
    have k := fun j m => l j (Finset.mem_insert_of_mem m)
    rw [Finset.sum_insert n, Finset.sum_insert n, add_comm (Env.tap _ _), ← add_assoc, add_comm (τ.H _ _)]
    refine (ih k).addH ?_ g (l i (by simp)) (by rw [Test.widen_plain]; exact Test.fst_le)
    rw [Test.solid_plain]
    exact .add (Knows.stamp_l.mpr .refl) (.sum fun j m => (k j m).tap _)

lemma Good.H_pi (g : τ.Good A) [Fintype ι] {f : E.Ω → ∀ i, F' i}
    (l : ∀ i, τ.Live A (fun x => f x i)) :
    τ.H A f ≤ ∑ i, τ.H A (fun x => f x i) := by
  refine ((g.bundle fun i _ => l i).down (add_le_add le_rfl ?_)).boundH g (Live.pi l)
  exact Test.exact_le.mpr fun _ _ a => funext fun i =>
    a.eq (Test.le_sum (T := fun i => Env.tap (fun x => f x i) 1) (Finset.mem_univ i))

variable {s : Finset E.Root}

lemma Live.enlarge_left (l : τ.Live A f) (s B) :
    (τ.enlarge s).Live (A+B) f :=
  (l.persist (extends_left ..)).up Test.fst_le

lemma Live.enlarge_right (l : (start s).Live B f) (τ : E.Trace) (A) :
    (τ.enlarge s).Live (A+B) f :=
  (l.persist (extends_right ..)).up Test.snd_le

lemma Good.H_left (g : τ.Good A) (r : (start s).Good B) (d : Disjoint τ.roots s)
    (l : τ.Live A f) : (τ.enlarge s).H (A+B) f = τ.H A f := by
  rw [H,Test.add_stamp,add_right_comm]
  exact (g.read l 1).spectate r d

lemma Good.H_right (g : τ.Good A) (r : (start s).Good B) (d : Disjoint τ.roots s)
    (l : (start s).Live B f) : (τ.enlarge s).H (A+B) f = (start s).H B f := by
  rw [H,Test.add_stamp,add_assoc]
  exact ((g.stamp 0).enlarge_p (r.read l 1) d).trans (by rw [g.zero,zero_add]; rfl)

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end
