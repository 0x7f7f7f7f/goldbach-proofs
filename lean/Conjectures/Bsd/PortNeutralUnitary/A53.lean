import Conjectures.Bsd.PortNeutralUnitary.A52

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Builder.Barr.lean
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
open Filter
universe u v w
namespace Seed
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Probe (s : Seed P Cut) where
  X : O
  c : Cut X
variable (s : Seed P Cut)

structure Edge (j k : s.Probe) where
  p : Hom k.X j.X
  hit : s.map p k.c = j.c

inductive Path : s.Probe → Type (max u v w)
  | root (j) : Path j
  | step {j k} (p : Path j) (e : s.Edge j k) : Path k

structure Node where
  j : s.Probe
  p : s.Path j
namespace Node
variable {s}

abbrev child (a : s.Node) {k} (e : s.Edge a.j k) : s.Node := ⟨_, a.p.step e⟩

def Next (a b : s.Node) : Prop :=
  ∃ k, ∃ e : s.Edge a.j k, b = a.child e

instance : Preorder s.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_child (a : s.Node) {k} (e : s.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

theorem induction {a : s.Node} {P : s.Node → Prop}
    (ha : P a)
    (step : ∀ b ≥ a, P b → ∀ k (e : s.Edge b.j k), P (b.child e)) :
    ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k,e,rfl⟩ := g
    exact step _ h ih k e
end Node

def denseFilter : Filter s.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b,hb,j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b,hb,j⟩ := h a
    let ⟨d,hd,j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

theorem eventually_denseFilter {p : s.Node → Prop} :
    (∀ᶠ a in s.denseFilter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c := Iff.rfl

abbrev DataAt (X : O) (a : s.Node) := Hom a.j.X X

def Compat {X : O} (x : ∀ a, s.DataAt X a) (a : s.Node) : Prop :=
  ∀ (k) (e : s.Edge a.j k), x (a.child e) = P.comp (x a) e.p

abbrev restrictData {X : O} {a : s.Node} (v : s.DataAt X a)
    {k} (e : s.Edge a.j k) : s.DataAt X (a.child e) := P.comp v e.p

theorem section_rec (D : s.Node → Type v)
    (base : ∀ j, D ⟨_, .root j⟩)
    (step : ∀ (a : s.Node) (k) (e : s.Edge a.j k), D a → D (a.child e)) :
    ∃ x : ∀ a, D a,
      (∀ j, x ⟨_, .root j⟩ = base j) ∧
      ∀ a k (e : s.Edge a.j k), x (a.child e) = step a k e (x a) :=
  ⟨fun a => Path.rec (motive := fun j p => D ⟨j,p⟩) base
    (fun p e => step ⟨_,p⟩ _ e) a.p, fun _ => rfl, fun _ _ _ => rfl⟩

theorem patch {X : O} (Q : ∀ a, s.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, Q b v)
    (persists : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e)) :
    ∃ x : ∀ a, s.DataAt X a, ∀ᶠ a in s.denseFilter, Q a (x a) ∧ s.Compat x a := by
  classical
  let fixAt (a) (v) :=
    if Q a v then v else if h : ∃ v, Q a v then h.choose else v
  have spec a v (h : ∃ v, Q a v) : Q a (fixAt a v) := by
    dsimp only [fixAt]
    rw [dite_eq_left h]; split
    · assumption
    · exact h.choose_spec
  obtain ⟨x,xroot,xstep⟩ := s.section_rec (s.DataAt X) (fun _ => fixAt _ 0)
    (fun _ _ e v => fixAt _ (s.restrictData v e))
  have xp a (h : ∃ v, Q a v) : Q a (x a) := by
    rcases a with ⟨j,p⟩
    cases p with
    | root => rw [xroot]; exact spec _ _ h
    | step p e =>
      change Q _ (x ((Node.mk _ p).child e))
      rw [xstep]; exact spec _ _ h
  refine ⟨x, s.eventually_denseFilter.mpr fun a => ?_⟩
  obtain ⟨a',haa,H⟩ := s.eventually_denseFilter.mp persists a
  obtain ⟨b,hb,v,hv⟩ := exists_loc a'
  have pk : ∀ c ≥ b, Q c (x c) := by
    refine Node.induction (xp b ⟨v,hv⟩) fun c hc ih k e => ?_
    exact xp _ ⟨_, H _ (hb.trans hc) _ ih k e⟩
  refine ⟨b, haa.trans hb, fun c hc => ⟨pk c hc, fun k e => ?_⟩⟩
  rw [xstep]
  dsimp only [fixAt]
  rw [ite_eq_left (H c (hb.trans hc) _ (pk c hc) k e)]
variable {A B : O}

def sec (A) : AddSubgroup ((a : s.Node) → s.DataAt A a) := {
  carrier := {x | ∀ᶠ a in s.denseFilter, s.Compat x a}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall (fun _ _ _ => (P.zero_comp _ _).symm)
  , add_mem' {x y} hx hy := (show (∀ᶠ a in s.denseFilter, s.Compat (x+y) a) from
    ((show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).and hy).mono (by
      rintro a ⟨hx,hy⟩ k e
      rw [Pi.add_apply, Pi.add_apply, hx, hy, P.sumComp]))
  neg_mem' {x} hx := (show (∀ᶠ a in s.denseFilter, s.Compat (-x) a) from
    (show (∀ᶠ a in s.denseFilter, s.Compat x a) from hx).mono (by
      intro a hx k e
      rw [Pi.neg_apply, Pi.neg_apply, hx, P.neg_comp]))
}

theorem ever (x : s.sec A) : ∀ᶠ a in s.denseFilter, s.Compat x.1 a := x.2

def secAct (f : Hom A B) : s.sec A →+ s.sec B :=
  AddMonoidHom.mk'
    (fun x => ⟨fun a => P.comp f (x.1 a), (show (∀ᶠ a in s.denseFilter, s.Compat _ a) from
      (s.ever x).mono (by intro a hx k e; dsimp; rw [hx, P.comp_assoc]))⟩)
    (fun _ _ => Subtype.ext (funext (fun _ => P.comp_add ..)))

def secCut (u : Cut A) : AddSubgroup (s.sec A) := {
  carrier := {x | ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u}
  zero_mem' := by simp
  , add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    exact (hx.and hy).mono (fun _ h => (s.map_add _ _ _).trans (sup_le h.1 h.2))
  neg_mem' {x} hx := by
    simpa using hx
}

theorem secCut_mem (u : Cut A) (x : s.sec A) : x ∈ s.secCut u ↔
    ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u := Iff.rfl

theorem secCut_mono : Monotone (s.secCut (A := A)) := by
  intro _ _ h _ hx
  exact (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 hx).mono (fun _ hx => hx.trans h))

theorem secCut_act (f : Hom A B) (u : Cut A) (x : s.sec A) (h : x ∈ s.secCut u) :
    s.secAct f x ∈ s.secCut (s.map f u) := by
  refine (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 h).mono (fun a ha => ?_))
  exact (s.map_comp f (x.1 a) _).le.trans (s.monotone_map f ha)

def Stable (x : s.sec A) (a : s.Node) := ∀ b ≥ a, s.Compat x.1 b

theorem stable_mem (x : s.sec A) (a : s.Node) (h : s.Stable x a) (u : Cut A)
    (hx : x ∈ s.secCut u) :
    s.map (x.1 a) a.j.c ≤ u := by
  have same : ∀ b ≥ a, s.map (x.1 b) b.j.c = s.map (x.1 a) a.j.c := by
    apply Node.induction
    · rfl
    intro b hba eq k e
    rw [h b hba k e, s.map_comp, e.hit, eq]
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp ((s.secCut_mem _ _).mp hx) a
  exact (same b hba).symm.le.trans (H b le_rfl)

theorem mem_of_stable (x : s.sec A) (u : Cut A)
    (h : ∀ a, s.Stable x a → s.map (x.1 a) a.j.c ≤ u) :
    x ∈ s.secCut u := by
  apply (s.secCut_mem _ _).2
  apply s.eventually_denseFilter.mpr
  intro a
  obtain ⟨b,hba,H⟩ := s.eventually_denseFilter.mp (s.ever x) a
  exact ⟨b,hba,fun c hcb => h c (fun d hdc => H d (hcb.trans hdc))⟩

theorem generic (j : s.Probe) :
    ∃ x : s.sec j.X, x ∈ s.secCut j.c ∧ ∀ v, x ∈ s.secCut v → j.c ≤ v := by
  classical
  let D (a : s.Node) := {f : Hom a.j.X j.X // s.map f a.j.c ≤ j.c}
  let base (k : s.Probe) : {f : Hom k.X j.X // s.map f k.c ≤ j.c} :=
    if h : j = k then
      h ▸ (show {f : Hom j.X j.X // s.map f j.c ≤ j.c} from ⟨P.id _, by simp⟩)
    else ⟨0, by simp⟩
  obtain ⟨d,rt,st⟩ := s.section_rec D base (fun _ _ e f =>
    ⟨P.comp f.1 e.p, by rw [s.map_comp, e.hit]; exact f.2⟩)
  let x (a : s.Node) := (d a).1
  have hx (a) : s.Compat x a := fun k e => congrArg Subtype.val (st a k e)
  let x0 : s.sec j.X := ⟨x, show ∀ᶠ a in s.denseFilter, s.Compat x a from Eventually.of_forall hx⟩
  refine ⟨x0,(s.secCut_mem _ _).2 (Eventually.of_forall (fun a => (d a).2)),?_⟩
  intro v hv
  have h := s.stable_mem x0 ⟨j,.root j⟩ (fun _ _ => hx _) v hv
  change s.map ((d ⟨j,.root j⟩).1) j.c ≤ v at h
  rw [rt] at h
  simpa [base] using h

theorem lifts (pb : s.WeakPB) (f : Hom A B) (u : Cut A) (y : s.sec B)
    (hy : y ∈ s.secCut (s.map f u)) :
    ∃ x ∈ s.secCut u, y - s.secAct f x ∈ s.secCut ⊥ := by
  let Q (a : s.Node) (v : s.DataAt A a) : Prop :=
    s.map v a.j.c ≤ u ∧ s.map (y.1 a - P.comp f v) a.j.c ≤ ⊥
  have loc (a : s.Node) : ∃ c ≥ a, ∃ v, Q c v := by
    obtain ⟨b,hba,hb⟩ := s.eventually_denseFilter.mp
      ((s.ever y).and ((s.secCut_mem _ _).1 hy)) a
    obtain ⟨compat,image⟩ := hb b le_rfl
    obtain ⟨D,p,q,w,hp,hq,hh⟩ := pb (y.1 b) f _ _ image
    let e : s.Edge b.j ⟨D,w⟩ := ⟨p,hp⟩
    refine ⟨_, hba.trans (b.le_child e), q, hq, ?_⟩
    rw [compat _ e]
    exact hh.le
  have persist : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e) := by
    refine (s.ever y).mono ?_
    rintro a hy v ⟨h1,h2⟩ k e
    unfold Q restrictData
    rw [s.map_comp, e.hit, hy _ e, ← P.comp_assoc, ← P.sub_comp, s.map_comp, e.hit]
    exact ⟨h1,h2⟩
  obtain ⟨x,hx⟩ := s.patch Q loc persist
  let x0 : s.sec A := ⟨x,hx.mono (fun _ h => h.2)⟩
  exact ⟨x0, (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.1)),
    (s.secCut_mem _ _).2 (hx.mono (fun _ h => h.1.2))⟩

abbrev point (A) := s.sec A ⧸ s.secCut ⊥

abbrev proj (A) : s.sec A →+ s.point A := QuotientAddGroup.mk' _

def pointAct (f : Hom A B) : s.point A →+ s.point B :=
  QuotientAddGroup.map _ _ (s.secAct f) (by
    intro x hx
    change s.secAct f x ∈ s.secCut ⊥
    simpa using s.secCut_act f ⊥ x hx)

theorem pointAct_proj (f : Hom A B) (x : s.sec A) :
    s.pointAct f (s.proj A x) = s.proj B (s.secAct f x) := rfl

def pointCut (u : Cut A) : AddSubgroup (s.point A) := (s.secCut u).map (s.proj A)

theorem pointCut_proj (u : Cut A) (x : s.sec A) :
    s.proj A x ∈ s.pointCut u ↔ x ∈ s.secCut u := by
  constructor
  · rintro ⟨y,hy,h⟩
    have diff : y - x ∈ s.secCut ⊥ := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      exact (Base.map_sub (s.proj A) y x).trans (sub_eq_zero.mpr h)
    simpa using (s.secCut u).sub_mem hy (s.secCut_mono bot_le diff)
  · exact fun h => ⟨x,h,rfl⟩

theorem surj_proj (A) : Function.Surjective (s.proj A) := QuotientAddGroup.mk'_surjective _

theorem pointCut_map (pb : s.WeakPB) (f : Hom A B) (u : Cut A) :
    s.pointCut (s.map f u) = (s.pointCut u).map (s.pointAct f) := by
  ext b
  obtain ⟨y,rfl⟩ := s.surj_proj B b
  constructor
  · rw [s.pointCut_proj]
    intro h
    obtain ⟨x,hx,hd⟩ := s.lifts pb f u y h
    refine ⟨s.proj A x,(s.pointCut_proj _ _).mpr hx,?_⟩
    rw [s.pointAct_proj]
    symm
    rw [← sub_eq_zero, ← Base.map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hd
  · rintro ⟨a,ha,h⟩
    rw [← h]
    obtain ⟨x,rfl⟩ := s.surj_proj A a
    replace ha := (s.pointCut_proj _ _).mp ha
    rw [s.pointAct_proj, s.pointCut_proj]
    exact s.secCut_act f u x ha

theorem pointCut_comap (f : Hom A B) (v : Cut B) :
    s.pointCut (s.comap f v) = (s.pointCut v).comap (s.pointAct f) := by
  ext b
  obtain ⟨x,rfl⟩ := s.surj_proj A b
  rw [s.pointCut_proj, AddSubgroup.mem_comap, s.pointAct_proj, s.pointCut_proj,
    s.secCut_mem, s.secCut_mem]
  apply eventually_congr
  exact Eventually.of_forall fun a =>
    ((s.gc f _ _).symm.trans (by rw [← s.map_comp]; rfl))

def realize (pb : s.WeakPB) : Model s where
  El := s.point
  act := s.pointAct
  sub := s.pointCut
  act_id A := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.id_comp _)))
  act_comp f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.comp_apply, pointAct_proj, pointAct_proj, pointAct_proj]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.comp_assoc _ _ _)))
  act_add f g := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [AddMonoidHom.add_apply, pointAct_proj, pointAct_proj, pointAct_proj, ← Base.map_add]
    exact congrArg _ (Subtype.ext (funext (fun _ => P.sumComp _ _ _)))
  sub_le {A} u v := by
    constructor
    · intro h
      obtain ⟨x,hx,det⟩ := s.generic ⟨A,u⟩
      exact det v ((s.pointCut_proj _ _).mp (h ((s.pointCut_proj _ _).mpr hx)))
    · intro h
      exact AddSubgroup.map_mono (s.secCut_mono h)
  sub_top A := by
    apply top_unique
    intro a _
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    rw [pointCut_proj, secCut_mem]
    exact Eventually.of_forall (fun _ => le_top)
  sub_bot A := by
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    rw [AddSubgroup.mem_bot]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  sub_inf u v := by
    ext a
    obtain ⟨x,rfl⟩ := s.surj_proj _ a
    simp only [AddSubgroup.mem_inf, pointCut_proj, secCut_mem, le_inf_iff, eventually_and]
  sub_map := s.pointCut_map pb
  sub_comap := s.pointCut_comap

theorem WeakPB.exists_model {s : Seed P Cut} (pb : s.WeakPB) :
    ∃ m : Model.{u,v,w,max u v w} s, m.Intersection := by
  refine ⟨s.realize pb, ?_⟩
  intro A v S h
  change ∀ a : s.point A, (∀ u ∈ S, a ∈ s.pointCut u) → a ∈ s.pointCut v
  intro a
  obtain ⟨x,rfl⟩ := s.surj_proj _ a
  simp only [pointCut_proj]
  intro hx
  exact s.mem_of_stable _ _ (fun _ ha => h _ (fun u hu => s.stable_mem _ _ ha u (hx u hu)))
end Seed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end

-- Cat.Builder.SeedPlus.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Seed
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

theorem unit (f : Hom A B) (u) : u ≤ s.comap f (s.map f u) :=
  (s.gc f _ _).mp le_rfl

theorem counit (f : Hom A B) (v) : s.map f (s.comap f v) ≤ v :=
  (s.gc f _ _).mpr le_rfl

theorem comap_inf (f : Hom A B) (v w) :
    s.comap f (v ⊓ w) = s.comap f v ⊓ s.comap f w := (s.galois f).u_inf

@[simp] theorem comap_id (v : Cut A) : s.comap (P.id A) v = v :=
  eq_of_forall_le_iff fun u => by rw [← s.gc, map_id]

theorem comap_comp (f : Hom B C) (g : Hom A B) (v) :
    s.comap (P.comp f g) v = s.comap g (s.comap f v) :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_comp]

@[simp] theorem comap_zero (A B) (v) : s.comap (0 : Hom A B) v = ⊤ :=
  eq_top_iff.mpr ((s.gc _ _ _).mp (by simp))

@[simp] theorem comap_neg (f : Hom A B) (v) : s.comap (-f) v = s.comap f v :=
  eq_of_forall_le_iff fun u => by simp only [← s.gc, s.map_neg]

def box (u : Cut A) (v : Cut B) :=
  s.comap (P.fst A B) u ⊓ s.comap (P.snd A B) v

theorem le_box (z) (u : Cut A) (v : Cut B) :
    z ≤ s.box u v ↔ s.map (P.fst A B) z ≤ u ∧ s.map (P.snd A B) z ≤ v := by
  rw [box, le_inf_iff, s.gc, s.gc]

theorem box_eq (u : Cut A) (v : Cut B) :
    s.box u v = s.map (P.inl A B) u ⊔ s.map (P.inr A B) v := by
  apply le_antisymm
  · obtain ⟨h,k⟩ := (s.le_box ..).mp (show s.box u v ≤ _ from le_rfl)
    have e := s.map_add (P.comp (P.inl A B) (P.fst A B))
      (P.comp (P.inr A B) (P.snd A B)) (s.box u v)
    rw [P.biprod, map_id, map_comp, map_comp] at e
    exact e.trans (sup_le_sup (s.monotone_map _ h) (s.monotone_map _ k))
  · simp [le_box, map_sup, ← map_comp]

@[simp] theorem map_fst_box (u : Cut A) (v : Cut B) :
    s.map (P.fst A B) (s.box u v) = u := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem map_snd_box (u : Cut A) (v : Cut B) :
    s.map (P.snd A B) (s.box u v) = v := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem comap_inl_box (u : Cut A) (v : Cut B) :
    s.comap (P.inl A B) (s.box u v) = u := by
  simp [box, comap_inf, ← comap_comp]

@[simp] theorem comap_inr_box (u : Cut A) (v : Cut B) :
    s.comap (P.inr A B) (s.box u v) = v := by
  simp [box, comap_inf, ← comap_comp]

@[simp] theorem map_copair_box (f : Hom A C) (g : Hom B C) (u) (v) :
    s.map (P.copair f g) (s.box u v) = s.map f u ⊔ s.map g v := by
  simp [box_eq, map_sup, ← map_comp]

@[simp] theorem comap_pair_box (f : Hom C A) (g : Hom C B) (u) (v) :
    s.comap (P.pair f g) (s.box u v) = s.comap f u ⊓ s.comap g v := by
  simp [box, comap_inf, ← comap_comp]

theorem sup_eq_map (u v : Cut A) :
    u ⊔ v = s.map (P.copair (P.id A) (P.id A)) (s.box u v) := by simp

theorem inf_eq_comap (u v : Cut A) :
    u ⊓ v = s.comap (P.pair (P.id A) (P.id A)) (s.box u v) := by simp

theorem map_inl (B) (u : Cut A) :
    s.map (P.inl A B) u = s.box u ⊥ := by simp [box_eq]

theorem map_inr (A) (v : Cut B) :
    s.map (P.inr A B) v = s.box ⊥ v := by simp [box_eq]

theorem comap_fst (B) (u : Cut A) :
    s.comap (P.fst A B) u = s.box u ⊤ := by simp [box]

theorem comap_snd (A) (v : Cut B) :
    s.comap (P.snd A B) v = s.box ⊤ v := by simp [box]

@[simp] theorem box_le_box (u u' : Cut A) (v v' : Cut B) :
    s.box u v ≤ s.box u' v' ↔ u ≤ u' ∧ v ≤ v' := by simp [le_box]

@[simp] theorem box_bot_botP (A B) : s.box (⊥ : Cut A) (⊥ : Cut B) = ⊥ := by simp [box_eq]

@[simp] theorem box_top_top (A B) : s.box (⊤ : Cut A) (⊤ : Cut B) = ⊤ := by simp [box]

theorem box_inf (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊓ u') (v ⊓ v') = s.box u v ⊓ s.box u' v' := by
  simp only [box, comap_inf]
  exact inf_inf_inf_comm ..

theorem box_sup (u u' : Cut A) (v v' : Cut B) :
    s.box (u ⊔ u') (v ⊔ v') = s.box u v ⊔ s.box u' v' := by
  simp only [box_eq, map_sup]
  exact sup_sup_sup_comm ..
end Seed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.Model.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Seed.Model
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  (m : s.Model)
variable {A B C : O}

def actHom (A B) : Hom A B →+ (m.El A →+ m.El B) :=
  AddMonoidHom.mk' m.act m.act_add

@[simp] theorem act_zero (A B) : m.act (0 : Hom A B) = 0 :=
  (m.actHom A B).map_zero

theorem act_neg (f : Hom A B) : m.act (-f) = -m.act f :=
  (m.actHom A B).map_neg f

theorem act_sub (f g : Hom A B) : m.act (f - g) = m.act f - m.act g :=
  (m.actHom A B).map_sub f g

theorem act_act (f : Hom B C) (g : Hom A B) (x) :
    m.act f (m.act g x) = m.act (P.comp f g) x := by rw [act_comp]; rfl

def pair (A B) : m.El A × m.El B ≃+ m.El (P.plus A B) where
  toFun z := m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2
  invFun z := (m.act (P.fst A B) z, m.act (P.snd A B) z)
  left_inv z := by simp [act_act, m.act_id]
  right_inv z := by
    dsimp only
    rw [act_act, act_act, ← AddMonoidHom.add_apply, ← m.act_add]
    simp [P.biprod, m.act_id]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Base.map_add]
    exact add_add_add_comm ..

theorem pair_apply (A B z) :
    m.pair A B z = m.act (P.inl A B) z.1 + m.act (P.inr A B) z.2 := rfl

theorem pair_symm_apply (A B z) :
    (m.pair A B).symm z = (m.act (P.fst A B) z, m.act (P.snd A B) z) := rfl

@[simp] theorem fst_pair (A B z) : m.act (P.fst A B) (m.pair A B z) = z.1 :=
  congrArg Prod.fst ((m.pair A B).symm_apply_apply z)

@[simp] theorem snd_pair (A B z) : m.act (P.snd A B) (m.pair A B z) = z.2 :=
  congrArg Prod.snd ((m.pair A B).symm_apply_apply z)

@[simp] theorem pair_zero_right (A B x) :
    m.pair A B (x, 0) = m.act (P.inl A B) x := by simp [pair_apply]

@[simp] theorem pair_zero_left (A B y) :
    m.pair A B (0, y) = m.act (P.inr A B) y := by simp [pair_apply]

theorem act_pair (f : Hom C A) (g : Hom C B) (x) :
    m.act (P.pair f g) x = m.pair A B (m.act f x, m.act g x) := by
  simp [Preadd.pair, m.act_add, m.act_comp, pair_apply]

@[simp] theorem act_copair (f : Hom A C) (g : Hom B C) (z) :
    m.act (P.copair f g) (m.pair A B z) = m.act f z.1 + m.act g z.2 := by
  simp [Preadd.copair, m.act_add, m.act_comp]

theorem sub_mono : Monotone (m.sub (A := A)) :=
  fun _ _ e => (m.sub_le ..).mpr e

@[simp] theorem sub_inj (u v : Cut A) : m.sub u = m.sub v ↔ u = v := by
  simp [le_antisymm_iff, m.sub_le]

theorem subsingleton_el (h : (⊤ : Cut A) = ⊥) : Subsingleton (m.El A) := by
  have e (x : m.El A) : x = 0 := by
    have e : x ∈ m.sub ⊤ := by rw [sub_top]; trivial
    rwa [h, sub_bot] at e
  exact ⟨fun x y => (e x).trans (e y).symm⟩

@[simp] theorem pair_mem_box (u : Cut A) (v : Cut B) (z) :
    m.pair A B z ∈ m.sub (s.box u v) ↔ z.1 ∈ m.sub u ∧ z.2 ∈ m.sub v := by
  simp [box, sub_inf, sub_comap]

theorem sub_sup (u v : Cut A) : m.sub (u ⊔ v) = m.sub u ⊔ m.sub v := by
  apply le_antisymm _ (sup_le (m.sub_mono le_sup_left) (m.sub_mono le_sup_right))
  rw [s.sup_eq_map, sub_map]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,rfl⟩ := (m.pair A A).surjective x
  have hx := (m.pair_mem_box ..).mp hx
  rw [act_copair, act_id]
  exact AddSubgroup.mem_sup.mpr ⟨_,hx.1,_,hx.2,rfl⟩

theorem act_mem_map (f : Hom A B) {u} {x} (hx : x ∈ m.sub u) :
    m.act f x ∈ m.sub (s.map f u) := by rw [sub_map]; exact ⟨x,hx,rfl⟩

theorem map_le (f : Hom A B) (u v) :
    s.map f u ≤ v ↔ ∀ x ∈ m.sub u, m.act f x ∈ m.sub v := by
  rw [s.gc, ← m.sub_le, m.sub_comap]
  exact ⟨fun h _ e => h e, fun h _ e => h _ e⟩

theorem act_eq_zero (f : Hom A B) :
    m.act f = 0 ↔ s.map f ⊤ = ⊥ := by
  rw [← le_bot_iff, m.map_le, sub_top, sub_bot]
  exact ⟨fun h _ _ => by rw [h]; rfl,
    fun h => AddMonoidHom.ext fun x => h x trivial⟩

theorem act_eq (f g : Hom A B) :
    m.act f = m.act g ↔ s.map (f - g) ⊤ = ⊥ := by
  rw [← m.act_eq_zero, act_sub, sub_eq_zero]
end Seed.Model
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.ModelRaw.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Seed.Model
universe v w
variable {O : Type 1} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} (m : Model.{1,v,w,1} s)
  (Z : O) (hz : (⊤ : Cut Z) = ⊥)
variable {A B C : O}

theorem pair_inl (A B) :
    m.act (P.inl A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inl _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_right ..).symm

theorem pair_inr (A B) :
    m.act (P.inr A B) =
      (m.pair A B).toAddMonoidHom.comp (AddMonoidHom.inr _ _) :=
  AddMonoidHom.ext fun _ => (m.pair_zero_left ..).symm

def wires (A B) : AddSubgroup (m.El A →+ m.El B) := {
  carrier := Set.range m.act
  zero_mem' := ⟨0, m.act_zero A B⟩
  , add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_add f g⟩
  neg_mem' := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_, m.act_neg f⟩
}

def raw (Z : O) (hz : (⊤ : Cut Z) = ⊥) : Raw O m.El where
  zero := Z
  plus := P.plus
  pair := m.pair
  wire := m.wires
  good U := U ∈ Set.range m.sub
  zero_subsingleton := m.subsingleton_el hz
  wire_id A := ⟨_, m.act_id A⟩
  wire_comp := by
    rintro A B C _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨_, m.act_comp f g⟩
  wire_inl A B := ⟨_, m.pair_inl A B⟩
  wire_inr A B := ⟨_, m.pair_inr A B⟩
  wire_fst A B := ⟨P.fst A B, rfl⟩
  wire_snd A B := ⟨P.snd A B, rfl⟩
  good_top A := ⟨_, m.sub_top A⟩
  good_bot A := ⟨_, m.sub_bot A⟩
  good_inf := by
    rintro A _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_, m.sub_inf u v⟩
  good_map := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_map f u⟩
  good_comap := by
    rintro A B _ _ ⟨f,rfl⟩ ⟨u,rfl⟩
    exact ⟨_, m.sub_comap f u⟩

theorem admits (f : Hom A B) : ((m.raw Z hz)).Admits (m.act f) := ((m.raw Z hz)).admits_wire ⟨f,rfl⟩

theorem good (u : Cut A) : ((m.raw Z hz)).good (m.sub u) := ⟨u,rfl⟩

def display : s.Display ((m.raw Z hz)).sheet where
  obj := ((m.raw Z hz)).obj
  arr f := ((m.raw Z hz)).arrow _ (m.admits Z hz f)
  cut u := ((m.raw Z hz)).cut _ (m.good Z hz u)
  arr_on _ := ((m.raw Z hz)).arrow_on ..
  arr_id A :=
    (((m.raw Z hz)).arrow_congr (m.act_id A)).trans (((m.raw Z hz)).arrow_id _)
  arr_comp g f :=
    (((m.raw Z hz)).arrow_congr (m.act_comp g f)).trans
      (((m.raw Z hz)).arrow_comp _ (m.admits Z hz g) _ (m.admits Z hz f))
  arr_add f g :=
    (((m.raw Z hz)).arrow_congr (m.act_add f g)).trans
      (((m.raw Z hz)).arrow_add _ (m.admits Z hz f) _ (m.admits Z hz g))
  cut_top A :=
    (((m.raw Z hz)).cut_congr (m.sub_top A)).trans (((m.raw Z hz)).cut_top _)
  cut_bot A :=
    (((m.raw Z hz)).cut_congr (m.sub_bot A)).trans (((m.raw Z hz)).cut_bot _)
  cut_inf u v :=
    (((m.raw Z hz)).cut_congr (m.sub_inf u v)).trans (((m.raw Z hz)).cut_inf _ _ (m.good Z hz u) (m.good Z hz v))
  cut_map f u :=
    (((m.raw Z hz)).cut_congr (m.sub_map f u)).trans (((m.raw Z hz)).cut_map _ (m.admits Z hz f) _ (m.good Z hz u))
  cut_comap f v :=
    (((m.raw Z hz)).cut_congr (m.sub_comap f v)).trans (((m.raw Z hz)).cut_comap _ (m.admits Z hz f) _ (m.good Z hz v))

theorem simulation : (m.display Z hz).Simulation where
  obj_plus _ _ := rfl
  arr_inl A B := by
    refine Eq.trans ?_ (((m.raw Z hz)).arrow_inl A B)
    exact ((m.raw Z hz)).arrow_congr (hf := m.admits Z hz _) (m.pair_inl A B)
  arr_inr A B := by
    refine Eq.trans ?_ (((m.raw Z hz)).arrow_inr A B)
    exact ((m.raw Z hz)).arrow_congr (hf := m.admits Z hz _) (m.pair_inr A B)
  arr_fst _ _ := rfl
  arr_snd _ _ := rfl
  cut_le u v :=
    (((m.raw Z hz)).cut_le_cut _ _ (m.good Z hz u) (m.good Z hz v)).trans (m.sub_le u v)
  cut_surj {A} {_} h := by
    obtain ⟨U,hU,rfl⟩ := ((m.raw Z hz)).exists_cut (A := A) h
    obtain ⟨u,rfl⟩ := hU
    exact ⟨u,rfl⟩
  obj_bij := ⟨((m.raw Z hz)).obj_injective, ((m.raw Z hz)).obj_surjective⟩

theorem display_zero : (m.display Z hz).obj Z = 0 := rfl

theorem intersection (h : m.Intersection) : (m.display Z hz).Intersection := by
  intro A v S hv x hx hall
  obtain ⟨x,rfl⟩ := (((m.raw Z hz)).mem_full A x).mp hx
  refine (((m.raw Z hz)).single_mem_cut _ (m.good Z hz v) _).mpr (h v S hv x ?_)
  exact fun w hw => (((m.raw Z hz)).single_mem_cut _ (m.good Z hz w) _).mp (hall w hw)
end Seed.Model
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.Simulation.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Seed
variable {O : Type 1} {Hom : O → O → Type 1} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type 1}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}

theorem WeakPB.exists_simulation (pb : s.WeakPB)
    (Z : O) (hz : (⊤ : Cut Z) = ⊥) :
    ∃ (C : Sheet) (F : s.Display C),
      F.Simulation ∧ F.obj Z = 0 ∧ F.Intersection := by
  obtain ⟨m,h⟩ := pb.exists_model
  exact ⟨_, _, m.simulation Z hz, m.display_zero Z hz, m.intersection Z hz h⟩
end Seed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- C03.Envelope.Present.lean
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder.Preadd.Pretopology
open Sheet
variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] {P : Preadd O Hom}
  (T : P.Pretopology)
section
variable {S : Sheet} (F : T.seed.Display S) (hF : F.Simulation) {A B : O}

theorem cut_image (f : Hom A B) : F.cut (T.image f) = (F.arr f).im := by
  rw [← T.map_top, F.cut_map, F.cut_top, Arr.map_full (F.arr_on f).src]

theorem send_cover (e : Hom A B) (he : T.Cover e) : (F.arr e).Epi := by
  unfold Arr.Epi
  rw [← cut_image, T.image_top he, F.cut_top, (F.arr_on e).tgt]
include hF

theorem realized {U : S.Cut} (hu : U ≤ (F.obj A).full) :
    ∃ (B : O) (f : Hom B A), (F.arr f).im = U := by
  obtain ⟨V, rfl⟩ := hF.cut_surj hu
  obtain ⟨B, f, rfl⟩ := T.represent V
  exact ⟨_, f, (cut_image T F f).symm⟩

theorem im_bot_iff (f : Hom A B) : (F.arr f).im = ⊥ ↔ f = 0 := by
  rw [← cut_image]
  constructor
  · intro h
    apply T.image_bot
    exact le_bot_iff.mp ((hF.cut_le _ _).mp (by rw [h]; exact bot_le))
  · rintro rfl
    rw [T.image_zero, F.cut_bot]

theorem zero_iff (f : Hom A B) :
    F.arr f = (F.obj A).zero (F.obj B) ↔ f = 0 :=
  (Arr.eq_zero_iff_im (F.arr_on f)).trans (im_bot_iff T F hF f)

theorem faithful : Function.Injective (@F.arr A B) := by
  intro f g h
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← zero_iff T F hF, F.arr_add, h, ← F.arr_add]
  exact (zero_iff T F hF _).mpr (add_neg_cancel _)

theorem send_mono {f : Hom A B} (hf : P.LeftCancel f) : (F.arr f).Mono := by
  have k := (F.arr f).ker_le_full
  rw [(F.arr_on f).src] at k
  obtain ⟨_, g, hg⟩ := realized T F hF k
  rw [Arr.Mono, ← hg, im_bot_iff T F hF]
  apply hf
  rw [← im_bot_iff T F hF, F.arr_comp, Arr.im_comp, hg, Arr.map_ker]

theorem span_cover (f : S.Arr) (hf : (Sheet.Arr.On f (F.obj A) (F.obj B))) :
    ∃ (D : O) (e : Hom D A) (g : Hom D B), T.Cover e ∧ (Sheet.Arr.comp f (F.arr e)) = F.arr g := by
  have hk := hf.graph_le_full
  change f.graph ≤ ((Sheet.HasPlus.plus (F.obj A) (F.obj B))).full at hk
  rw [← hF.obj_plus] at hk
  obtain ⟨C, r, hr⟩ := realized T F hF hk
  let a := P.comp (P.fst A B) r
  let b := P.comp (P.snd A B) r
  have comm : (Sheet.Arr.comp f (F.arr a)) = F.arr b := by
    refine Arr.ext
      ((F.arr_on a).src.trans (F.arr_on b).src.symm)
      (hf.tgt.trans (F.arr_on b).tgt.symm) ?_
    intro x
    have h := (F.arr r).apply_mem_im x
    rw [hr, hf.mem_graph] at h
    simp only [a, b, F.arr_comp, hF.arr_fst, hF.arr_snd, Arr.comp_apply]
    exact h.2
  have lea : T.image (P.id A) ≤ T.image a := by
    apply (hF.cut_le _ _).mp
    rw [T.image_id, F.cut_top, cut_image, F.arr_comp, hF.arr_fst,
      Arr.im_comp, hr]
    intro x hx
    rw [Arr.mem_map]
    exact ⟨_, hf.mem_graph_apply x, by rw [Ob.fst_zip, Ob.id_apply hx]⟩
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp lea
  rw [P.id_comp] at eq
  exact ⟨_, e, P.comp b h, he, by
    rw [eq, F.arr_comp, ← Arr.comp_assoc, comm, F.arr_comp b]⟩

theorem full (f : S.Arr) (hf : (Sheet.Arr.On f (F.obj A) (F.obj B))) :
    ∃ k : Hom A B, F.arr k = f := by
  obtain ⟨D, e, g, he, fe⟩ := span_cover T F hF f hf
  have kills : ∀ ⦃C⦄ (w : Hom C D), P.comp e w = 0 → P.comp g w = 0 := by
    intro C w ew
    rw [← zero_iff T F hF] at ew ⊢
    rw [F.arr_comp, ← fe, Arr.comp_assoc, ← F.arr_comp, ew, Arr.comp_zero, hf.tgt]
  obtain ⟨k, ke⟩ := T.descend e g he kills
  refine ⟨k, (send_cover T F e he).cancel
      ((F.arr_on e).tgt.trans (F.arr_on k).src.symm)
      ((F.arr_on e).tgt.trans hf.src.symm) ?_⟩
  rw [← F.arr_comp, ke, fe]

theorem of_simulation : Nonempty S.Reg ∧ Nonempty (T.Rep S) := by
  constructor
  · have H (X : S.Ob) (U : S.Cut) (hu : U ≤ X.full) :
        ∃ i : S.Arr, i.tgt = X ∧ i.Mono ∧ i.im = U := by
      obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
      obtain ⟨_, f, eq⟩ := realized T F hF hu
      obtain ⟨_, e, m, he, hm, rfl⟩ := T.factor f
      refine ⟨F.arr m, (F.arr_on m).tgt, send_mono T F hF hm, ?_⟩
      rw [← eq, ← cut_image, ← cut_image, T.image_comp_cover m e he]
    exact ⟨{
      incl X U h := (H X U h).choose
      incl_tgt X U h := (H X U h).choose_spec.1
      incl_mono X U h := (H X U h).choose_spec.2.1
      incl_im X U h := (H X U h).choose_spec.2.2
    }⟩
  · exact ⟨{
      obj := F.obj
      arr := F.arr
      obj_bij := hF.obj_bij
      arr_on := F.arr_on
      faithful := fun h => faithful T F hF h
      full := full T F hF
      arr_id := F.arr_id
      arr_comp := F.arr_comp
      arr_add := F.arr_add
      obj_plus := hF.obj_plus
      arr_inl := hF.arr_inl
      arr_inr := hF.arr_inr
      arr_fst := hF.arr_fst
      arr_snd := hF.arr_snd
      epi := send_cover T F
    }⟩
end

theorem exists_rep : ∃ S : Sheet, Nonempty S.Reg ∧ Nonempty (T.Rep S) := by
  obtain ⟨Z,e⟩ := T.has_zero
  obtain ⟨S,F,h,_,_⟩ := T.seed_weakPB.exists_simulation Z
    (by rw [← T.image_id, e, T.image_zero])
  exact ⟨_, of_simulation T F h⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder.Preadd.Pretopology
end

-- C03.Envelope.Model.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope.Livery
open Builder Sheet

theorem weak_pullback {O : Type 1} {Hom : O → O → Type 1}
    [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)
    (kernel : ∀ ⦃A B⦄ (f : Hom A B), ∃ (K : O) (i : Hom K A),
      P.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : Hom D A), P.comp f u = 0 → ∃ w, P.comp i w = u)
    {A B X} (f : Hom A X) (g : Hom B X) :
    ∃ (C : O) (p : Hom C A) (q : Hom C B), P.comp f p = P.comp g q ∧
      ∀ ⦃D⦄ (u : Hom D A) (v : Hom D B),
        P.comp f u = P.comp g v →
        ∃ w, P.comp p w = u ∧ P.comp q w = v := by
  obtain ⟨C, i, hi, h⟩ := kernel (P.copair f (-g))
  refine ⟨C, P.comp (P.fst A B) i, P.comp (P.snd A B) i, ?_, ?_⟩
  · rw [Preadd.copair, P.sumComp, P.comp_assoc, P.comp_assoc, P.neg_comp,
      ← sub_eq_add_neg, sub_eq_zero] at hi
    exact hi
  · intro D u v huv
    have hzero : P.comp (P.copair f (-g)) (P.pair u v) = 0 := by
      rw [P.copair_pair, P.neg_comp, huv, add_neg_cancel]
    obtain ⟨w, hw⟩ := h _ hzero
    exact ⟨w, by rw [P.comp_assoc, hw, P.fst_pair], by rw [P.comp_assoc, hw, P.snd_pair]⟩
variable {G : Sheet} (L : Livery G) {A B C : L.Obj}

structure Hom (A B : L.Obj) where
  arr : G.Arr
  adm : L.Adm A B arr
namespace Hom
variable {L}

theorem ext {f g : L.Hom A B} (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

theorem on (f : L.Hom A B) : (Sheet.Arr.On f.arr (L.η A) (L.η B)) := L.on f.adm

@[simp] theorem src (f : L.Hom A B) : f.arr.src = L.η A := f.on.src

@[simp] theorem tgt (f : L.Hom A B) : f.arr.tgt = L.η B := f.on.tgt

theorem par (f g : L.Hom A B) : f.arr.Par g.arr := f.on.par g.on

instance : Zero (L.Hom A B) := ⟨⟨_, L.zero ..⟩⟩

instance : Add (L.Hom A B) := ⟨fun f g => ⟨_, L.add f.adm g.adm⟩⟩

instance : Neg (L.Hom A B) := ⟨fun f => ⟨_, L.neg f.adm⟩⟩

theorem arr_zero : (0 : L.Hom A B).arr = (L.η A).zero (L.η B) := rfl

theorem arr_add (f g : L.Hom A B) : (f + g).arr = f.arr + g.arr := rfl

theorem arr_neg (f : L.Hom A B) : (-f).arr = -f.arr := rfl

instance : AddCommGroup (L.Hom A B) := {
  nsmul := nsmulRec
  zsmul := zsmulRec
  , add_assoc f g h := ext (Arr.add_assoc_of (f.par g) (g.par h))
  , add_comm f g := ext (Arr.add_comm_of (f.par g))
  , add_zero f := ext (Arr.add_zero_arr f.arr _ _)
  zero_add f := ext ((Arr.add_comm_of (par 0 f)).trans (Arr.add_zero_arr f.arr _ _))
  neg_add_cancel f := by
    apply ext
    rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr, src, tgt, arr_zero]
}
end Hom

def preadd : Preadd L.Obj L.Hom where
  id A := ⟨_, L.id A⟩
  comp g f := ⟨_, L.comp g.adm f.adm⟩
  plus := L.plus
  inl A B := ⟨_, L.inl A B⟩
  inr A B := ⟨_, L.inr A B⟩
  fst A B := ⟨_, L.fst A B⟩
  snd A B := ⟨_, L.snd A B⟩
  id_comp f := Hom.ext (Arr.id_comp f.tgt)
  comp_id f := Hom.ext (Arr.comp_id f.src)
  comp_assoc _ _ _ := rfl
  comp_add h f g := Hom.ext (Arr.comp_add h.arr (f.par g))
  sumComp f g h := Hom.ext (Arr.add_comp (f.par g) h.arr)
  fst_inl A B := Hom.ext Ob.fst_inl
  fst_inr A B := Hom.ext Ob.fst_inr
  snd_inl A B := Hom.ext Ob.snd_inl
  snd_inr A B := Hom.ext Ob.snd_inr
  biprod A B := Hom.ext ((Arr.inl_fst_add_inr_snd (L.η A) (L.η B)).trans
    (congrArg Ob.id (L.eta_plus A B).symm))

theorem arr_comp (f : L.Hom B C) (g : L.Hom A B) :
    (L.preadd.comp f g).arr = (Sheet.Arr.comp f.arr g.arr) := rfl

theorem comp_zero (f : L.Hom B C) (g : L.Hom A B) :
    L.preadd.comp f g = 0 ↔ g.arr.im ≤ f.arr.ker := by
  rw [← Arr.comp_eq_zero_iff (g.tgt.trans f.src.symm), g.src, f.tgt]
  exact ⟨fun h => congrArg Hom.arr h, fun h => Hom.ext h⟩

theorem weak_kernel (f : L.Hom A B) :
    ∃ (K : L.Obj) (i : L.Hom K A), L.preadd.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : L.Hom D A), L.preadd.comp f u = 0 → ∃ w, L.preadd.comp i w = u := by
  obtain ⟨K, k, t, m, e⟩ := L.kernel f.adm
  refine ⟨K, ⟨k, L.adm t⟩, (L.comp_zero ..).mpr e.eq.le, ?_⟩
  intro D u hu
  have on := L.on (L.adm t)
  obtain ⟨w, hw, he⟩ := (Arr.exists_comp_eq_iff m (u.tgt.trans on.tgt.symm)).mpr
    (((L.comp_zero ..).mp hu).trans e.eq.ge)
  rw [u.src, on.src] at hw
  exact ⟨⟨w, L.drop_mono t m hw (he.symm ▸ u.adm)⟩, Hom.ext he⟩

def topo : L.preadd.Pretopology where
  Cover {A B} e := L.Tight A B e.arr ∧ e.arr.Epi
  has_zero := by
    obtain ⟨A, h⟩ := L.has_zero
    refine ⟨A, Hom.ext ?_⟩
    change (L.η A).id = (L.η A).zero (L.η A)
    rw [Arr.eq_zero_iff_im (show (Sheet.Arr.On ((L.η A).id) (L.η A) (L.η A)) from ⟨rfl,rfl⟩), Ob.im_id, h]
  cancel e f he h := by
    have h' := h.trans (L.preadd.zero_comp e _).symm
    exact Hom.ext (he.2.cancel (by simp) (by simp) (congrArg Hom.arr h'))
  descend e h he kill := by
    obtain ⟨K, k, t, _, ex⟩ := L.kernel e.adm
    have le : e.arr.ker ≤ h.arr.ker := ex.eq.ge.trans
      ((L.comp_zero ..).mp (kill ⟨k, L.adm t⟩ ((L.comp_zero ..).mpr ex.eq.le)))
    obtain ⟨w, hw, eq⟩ := (Arr.exists_eq_comp_iff he.2 (h.src.trans e.src.symm)).mpr le
    rw [e.tgt, h.tgt] at hw
    exact ⟨⟨w, L.drop_epi he.1 he.2 hw (eq.symm ▸ h.adm)⟩, Hom.ext eq⟩
  base_change e f he := by
    obtain ⟨D, p, q, t, ep, a, eq⟩ := L.base_change he.1 he.2 f.adm
    exact ⟨D, ⟨p, L.adm t⟩, ⟨q, a⟩, ⟨t, ep⟩, Hom.ext eq⟩
  factor f := by
    obtain ⟨C, e, m, t, ep, a, mono, eq⟩ := L.factor f.adm
    refine ⟨C, ⟨e, L.adm t⟩, ⟨m, a⟩, ⟨t, ep⟩, ?_, Hom.ext eq⟩
    intro D g h
    apply Hom.ext
    rw [Hom.arr_zero, Arr.eq_zero_iff_im g.on]
    exact bot_unique (((L.comp_zero ..).mp h).trans mono.ker.le)
  weak_pullback := weak_pullback L.preadd (fun _ _ f => L.weak_kernel f)
variable {L} {S : Sheet} (F : L.topo.Rep S)

def label : S.Ob ≃ L.Obj := (Equiv.ofBijective F.obj F.obj_bij).symm

theorem label_obj (A) : label F (F.obj A) = A := (label F).apply_symm_apply A

theorem obj_label (X) : F.obj (label F X) = X := (label F).symm_apply_apply X

def generic (f : S.Arr) : G.Arr :=
  (F.full f ⟨(obj_label F f.src).symm, (obj_label F f.tgt).symm⟩).choose.arr

theorem generic_arr (u : L.Hom A B) : generic F (F.arr u) = u.arr := by
  have aux {A' B'} (v : L.Hom A' B') (h : F.arr v = F.arr u) : v.arr = u.arr := by
    have ea : A' = A := F.obj_bij.1 (by rw [← (F.arr_on v).src, h, (F.arr_on u).src])
    have eb : B' = B := F.obj_bij.1 (by rw [← (F.arr_on v).tgt, h, (F.arr_on u).tgt])
    subst A' B'
    exact congrArg Hom.arr (F.faithful h)
  exact aux _ (F.full _ ⟨(obj_label F _).symm, (obj_label F _).symm⟩).choose_spec

theorem from_any (f : S.Arr) : ∃ A B, ∃ u : L.Hom A B, F.arr u = f :=
  ⟨_, _, F.full f ⟨(obj_label F f.src).symm, (obj_label F f.tgt).symm⟩⟩

theorem from_par {f g : S.Arr} (h : f.Par g) :
    ∃ A B, ∃ u v : L.Hom A B, F.arr u = f ∧ F.arr v = g := by
  obtain ⟨A,B,v,rfl⟩ := from_any F g
  obtain ⟨u,rfl⟩ := F.full f ⟨h.1.trans (F.arr_on v).src, h.2.trans (F.arr_on v).tgt⟩
  exact ⟨_, _, u, v, rfl, rfl⟩

theorem adm_generic (f : S.Arr) :
    L.Adm (label F f.src) (label F f.tgt) (generic F f) := by
  obtain ⟨_,_,u,rfl⟩ := from_any F f
  rw [(F.arr_on u).src, (F.arr_on u).tgt, label_obj, label_obj, generic_arr]
  exact u.adm

def map : S.Map G where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob X := L.η (label F X)
  arr := generic F
  src_arr f := (L.on (adm_generic F f)).src
  tgt_arr f := (L.on (adm_generic F f)).tgt
  arr_id' X _ := by
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    rw [← F.arr_id, generic_arr, label_obj]
    rfl
  arr_add' f g h _ _ := by
    obtain ⟨_, _, u, v, rfl, rfl⟩ := from_par F h
    rw [← F.arr_add, generic_arr, generic_arr, generic_arr]
    rfl
  arr_comp' g f h _ _ _ := by
    obtain ⟨_,_,u,rfl⟩ := from_any F f
    obtain ⟨v,hv⟩ := F.full g
      ⟨h.symm.trans (F.arr_on u).tgt, (obj_label F g.tgt).symm⟩
    rw [← hv, ← F.arr_comp, generic_arr, generic_arr, generic_arr, arr_comp]

theorem faithful : (map F).Faithful := by
  constructor
  intro f g p _ _ h
  change generic F f = generic F g at h
  obtain ⟨_, _, u, v, rfl, rfl⟩ := from_par F p
  rw [generic_arr, generic_arr] at h
  rw [Hom.ext h]

def model : L.Model (map F) where
  label := label F
  plus X Y := by
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.obj_plus, label_obj, label_obj, label_obj]
    rfl
  eta _ := rfl
  fst X Y := by
    change generic F _ = (L.η (label F X)).fst (L.η (label F Y))
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.arr_fst, generic_arr, label_obj, label_obj]
    rfl
  snd X Y := by
    change generic F _ = (L.η (label F X)).snd (L.η (label F Y))
    obtain ⟨A,rfl⟩ := F.obj_bij.2 X
    obtain ⟨B,rfl⟩ := F.obj_bij.2 Y
    rw [← F.arr_snd, generic_arr, label_obj, label_obj]
    rfl
  adm := adm_generic F
  lift {X Y g} h :=
    let u : L.Hom (label F X) (label F Y) := ⟨g,h⟩
    ⟨F.arr u, by simpa only [obj_label] using F.arr_on u, generic_arr F u⟩
  epi {f} := by
    obtain ⟨_,_,u,rfl⟩ := from_any F f
    have he : (map F).arr (F.arr u) = u.arr := generic_arr F u
    rw [(F.arr_on u).src, (F.arr_on u).tgt, label_obj, label_obj, he]
    exact fun h e => F.epi u ⟨h,e⟩

theorem exists_model (L : Livery G) :
    ∃ (S : Sheet) (_ : S.Reg) (Q : S.Map G), Q.Total ∧ Q.Faithful ∧ Nonempty (L.Model Q) := by
  obtain ⟨S,⟨r⟩,⟨F⟩⟩ := L.topo.exists_rep
  exact ⟨S, r, map F, ⟨fun _ => trivial⟩, faithful F, ⟨model F⟩⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope.Livery
end
end

-- C03.Envelope.Weft.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope.Livery
open Sheet Sheet.Ob Sheet.Arr
variable {G B : Sheet} (L : Livery G)

structure Weft [G.Tensor] [Monoid L.Obj] : Prop where
  one : L.η 1 = 1
  mul (A B) : L.η (A * B) = L.η A * L.η B
  adm {A B C D f g} :
    L.Adm A B f → L.Adm C D g → L.Adm (A * C) (B * D) (f * g)
  swap (A B) : L.Adm (A * B) (B * A) ((L.η A).swap (L.η B))
  tight {A B f} : L.Tight A B f → ∀ C, L.Tight (A * C) (B * C) (f * (L.η C).id)
namespace Model
variable {L} [B.Reg] {Q : B.Map G} [Q.Total] [Q.Faithful]
  (m : L.Model Q) {f g : B.Arr}

abbrev Tight (f : B.Arr) :=
  L.Tight (m.label f.src) (m.label f.tgt) (Q.arr f)

private theorem im_ker (t : f.tgt = g.src) :
    (Q.arr f).im ≤ (Q.arr g).ker ↔ f.im ≤ g.ker := by
  (focus (rewrite [← comp_eq_zero_iff, ← comp_eq_zero_iff, ← Q.arr_compT, Q.src_arr, Q.tgt_arr, ← Q.arr_zeroT, Q.arr_injT]; rotate_left; exact par_iff.mpr ⟨Eq.trans (src_comp g f) (Eq.symm (src_zero f.src g.tgt)), Eq.trans (tgt_comp g f) (Eq.symm (tgt_zero f.src g.tgt))⟩; exact t; exact t; exact Eq.trans (Eq.trans (Q.tgt_arr f) (congrArg (fun x => Q.5 x) t)) (Eq.symm (Q.src_arr g)); try with_reducible rfl))

private theorem mono (h : (Q.arr f).Mono) : f.Mono := by
  let i := f.src.incl f.ker
  have t : i.tgt = f.src := tgt_incl ..
  have e : i.im = f.ker := im_incl f.ker_le_full
  have z := (im_ker (Q := Q) t).mpr e.le
  rw [h.ker] at z
  have v : i.im ≤ i.tgt.id.ker :=
    (im_ker (Q := Q) (by exact Eq.trans (tgt_incl f.src f.ker) (Eq.symm (Eq.trans (src_id i.tgt) (tgt_incl f.src f.ker))))).mp (z.trans bot_le)
  rwa [ker_id, e, le_bot_iff] at v

theorem im_le {i : B.Arr} (h : m.Tight i) (s : (Q.arr i).Mono)
    (t : f.tgt = i.tgt) (p : (Q.arr f).im ≤ (Q.arr i).im) : f.im ≤ i.im := by
  obtain ⟨g,hg,e⟩ := (exists_comp_eq_iff s (by exact Eq.trans (Eq.trans (Q.tgt_arr f) (congrArg (fun x => Q.5 x) t)) (Eq.symm (Q.tgt_arr i)))).mpr p
  rw [Q.src_arr, Q.src_arr, ← m.eta, ← m.eta i.src] at hg
  have a := L.drop_mono h s hg (by rw [e, ← t]; exact m.adm f)
  obtain ⟨k,hk,rfl⟩ := m.lift a
  refine (exists_comp_eq_iff (mono s) t).mp ⟨_,hk,?_⟩
  exact (Q.arr_injT (by exact par_iff.mpr ⟨Eq.trans (src_comp i k) (on_iff.mp hk).left, Eq.trans (tgt_comp i k) (Eq.symm t)⟩)).mp ((Q.arr_compT hk.tgt).trans e)

theorem exact {i : B.Arr} (h : m.Tight i) (s : (Q.arr i).Mono)
    (t : i.tgt = f.src) (e : Exact (Q.arr i) (Q.arr f)) : Exact i f := by
  refine ⟨t, le_antisymm ((im_ker t).mp e.eq.le) ?_⟩
  have k := im_incl f.ker_le_full
  refine k.ge.trans (m.im_le h s (by exact Eq.trans (tgt_incl f.src f.ker) (Eq.symm t)) ?_)
  rw [e.eq]
  exact (im_ker (by exact tgt_incl f.src f.ker)).mpr k.le

theorem kernel (f : B.Arr) : ∃ i : B.Arr, m.Tight i ∧ (Q.arr i).Mono ∧ i.Mono ∧
    Exact (Q.arr i) (Q.arr f) ∧ Exact i f := by
  obtain ⟨K,k,h,s,e⟩ := L.kernel (m.adm f)
  obtain ⟨X,rfl⟩ := m.label.surjective K
  obtain ⟨i,hi,rfl⟩ := m.lift (L.adm h)
  have a : m.Tight i := by unfold Tight; rwa [hi.src, hi.tgt]
  exact ⟨i, a, s, mono s, e, m.exact a s hi.tgt e⟩

theorem cover (e : f.Epi) : m.Tight f ∧ (Q.arr f).Epi := by
  obtain ⟨X,p,i,h,v,w,s,u⟩ := L.factor (m.adm f)
  obtain ⟨A,rfl⟩ := m.label.surjective X
  obtain ⟨k,hk,rfl⟩ := m.lift (L.adm h)
  obtain ⟨j,hj,rfl⟩ := m.lift w
  have z : (Sheet.Arr.comp j k) = f := (Q.arr_injT (by exact par_iff.mpr ⟨Eq.trans (src_comp j k) (on_iff.mp hk).left, Eq.trans (tgt_comp j k) (on_iff.mp hj).right⟩)).mp ((Q.arr_compT (by exact Eq.trans (on_iff.mp hk).right (Eq.symm (on_iff.mp hj).left))).trans u)
  have iso : j.Iso := ⟨mono s, Epi.of_comp (z.symm ▸ e)⟩
  have gen := Q.iso_arrT iso
  have a := m.adm j.inv
  rw [src_inv, tgt_inv, hj.src, hj.tgt, Q.arr_invT iso] at a
  rw [Tight, ← u]
  exact ⟨L.comp_cover h v w gen a, gen.epi.comp v (by exact Eq.trans (Eq.trans (Q.tgt_arr k) (congrArg (fun x => Q.5 x) (on_iff.mp hk).right)) (Eq.symm (Eq.trans (Q.src_arr j) (congrArg (fun x => Q.5 x) (on_iff.mp hj).left))))⟩

include m in
theorem mid : Q.MidExact := by
  apply Q.midExact_of_kernel (fun _ _ _ e => (m.cover e).2)
  intro f _ _
  obtain ⟨i,_,_,h,e,k⟩ := m.kernel f
  exact ⟨i, Q.dom_all _, h, k, e⟩

include m in
theorem strictAdd [G.Ab] [G.StrictZero] : Q.StrictAdd where
  zero := StrictZero.eq_zero _ Q.full_ob_zero
  fst X Y _ _ := m.fst X Y
  snd X Y _ _ := m.snd X Y
variable [G.Tensor] [Monoid L.Obj] (w : L.Weft)

structure Multiplicative [B.Tensor] : Prop where
  one : m.label 1 = 1
  mul (X Y) : m.label (X * Y) = m.label X * m.label Y

include w in
theorem tensor :
    ∃ (_ : B.Tensor) (_ : Q.Sym), m.Multiplicative ∧ Q.StrictMul := by
  let : Monoid B.Ob := m.label.monoid
  have o : m.label 1 = 1 := m.label.apply_symm_apply _
  have p (X Y) : m.label (X * Y) = m.label X * m.label Y :=
    m.label.apply_symm_apply _
  have u : Q.ob 1 = 1 := by rw [← m.eta, o, w.one]
  have v (X Y) : Q.ob (X * Y) = Q.ob X * Q.ob Y := by
    rw [← m.eta, p, w.mul, m.eta, m.eta]
  let s := Q.strictSplits u v
  have : s.Liftable := by
    apply Q.strictSplits_liftable
    · intro f g
      apply m.lift; rw [p,p]
      exact w.adm (m.adm f) (m.adm g)
    · intro X Y
      apply m.lift; rw [p,p,← m.eta, ← m.eta Y]
      exact w.swap _ _
  let := s.liftTensor
  exact ⟨s.liftTensor, s.liftSym, ⟨o,p⟩, Q.strictSplits_strictMul u v⟩
variable [B.Tensor] [Q.Sym] [Q.StrictMul]
include w

theorem tight_tensor (l : m.Multiplicative) (h : m.Tight f) (X : B.Ob) :
    m.Tight (f * X.id) := by
  rw [Tight, src_mul, tgt_mul, src_id, tgt_id, l.mul, l.mul, Q.arr_mulT,
    Q.arr_idT, ← m.eta]
  exact w.tight h _

theorem biexact [G.Biexact] (l : m.Multiplicative) : B.Biexact where
  flat X := by
    have b := Biexact.flat (Q.ob X)
    have : X.tensorRight.MidExact := by
      apply Map.midExact_of_kernel
      · intro f _ _ e
        obtain ⟨h,v⟩ := m.cover e
        apply m.epi (m.tight_tensor w l h X)
        rw [Q.arr_mulT, Q.arr_idT]
        exact b.epi_mul_id v
      · intro f _ _
        obtain ⟨i,h,s,t,e,k⟩ := m.kernel f
        refine ⟨i, by exact Map.dom_all (tensorRight X) i.src, t, k, ?_⟩
        apply m.exact (m.tight_tensor w l h X)
        · rw [Q.arr_mulT, Q.arr_idT]; exact b.mono_mul_id s
        · rw [tensorRight_arr, tgt_mul, src_mul, k.mid, tgt_id, src_id]
        · rw [tensorRight_arr, Q.arr_mulT, Q.arr_mulT, Q.arr_idT]; exact b e
    exact fun _ _ => X.tensorRight.exact_arrT
end Model

theorem realize [G.Ab] [G.StrictZero] [G.Tensor] [G.Biexact]
    [Monoid L.Obj] (w : L.Weft) :
    ∃ (B : Sheet) (_ : B.Reg) (_ : B.Tensor) (Q : B.Map G) (_ : Q.PP) (_ : Q.Sym)
      (m : L.Model Q),
      B.Biexact ∧ Q.Total ∧ Q.Faithful ∧ Q.StrictAdd ∧ Q.StrictMul ∧ m.Multiplicative := by
  obtain ⟨B, _, Q, _, _, ⟨m⟩⟩ := L.exists_model
  obtain ⟨_, _, mult, _⟩ := m.tensor w
  have := m.mid
  exact ⟨B, inferInstance, inferInstance, Q, Q.canonicalPP, inferInstance, m,
    m.biexact w mult, inferInstance, inferInstance, m.strictAdd, inferInstance, mult⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Envelope.Livery
end
end
end

-- C09.Chart.Graph.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
open Sheet Sheet.Ob Sheet.Arr
variable {G : Sheet}
namespace Triple
variable (A B C : G.Ob) {f g : G.Arr} {x y z : G.El}

def zip (x y z : G.El) : G.El := ((Sheet.HasPlus.plus A B)).zip C (A.zip B x y) z

lemma zip_memP (x y z) : zip A B C x y z ∈ ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full :=
  Ob.zip_memP ..

lemma zip_zero : zip A B C 0 0 0 = 0 := by
  rw [zip, zip_zero_zero, zip_zero_zero]

lemma zip_add (x y z x' y' z') :
    zip A B C (x+x') (y+y') (z+z') = zip A B C x y z + zip A B C x' y' z' := by
  rw [zip, Ob.zip_add, Ob.zip_add]; rfl

lemma exists_zip {a} (ha : a ∈ ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full) :
    ∃ x ∈ A.full, ∃ y ∈ B.full, ∃ z ∈ C.full, zip A B C x y z = a := by
  obtain ⟨b,hb,z,hz,rfl⟩ := Ob.exists_zip ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Ob.exists_zip hb
  exact ⟨x,hx,y,hy,z,hz,rfl⟩

def ac : G.Arr :=
  (Sheet.Arr.comp ((A.plusAssoc C B).inv) ((Sheet.Arr.comp (((Sheet.HasPlus.plus A.id (B.plusSwap C)))) (A.plusAssoc B C))))

lemma src_ac : (ac A B C).src = (Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C) := by unfold ac; exact Eq.trans (src_comp (plusAssoc A C B).inv ((HasPlus.plus A.id (plusSwap B C)).comp (plusAssoc A B C))) (Eq.trans (src_comp (HasPlus.plus A.id (plusSwap B C)) (plusAssoc A B C)) (src_plusAssoc A B C))

lemma tgt_ac : (ac A B C).tgt = (Sheet.HasPlus.plus (((Sheet.HasPlus.plus A C))) B) := by unfold ac; exact Eq.trans (tgt_comp (plusAssoc A C B).inv ((HasPlus.plus A.id (plusSwap B C)).comp (plusAssoc A B C))) (Eq.trans (tgt_inv (plusAssoc A C B)) (src_plusAssoc A C B))

lemma ac_zip (x y z) : ac A B C (zip A B C x y z) = zip A C B x z y := by
  (focus (rewrite [ac, comp_apply, comp_apply, zip, plusAssoc_zip, plus_zip, tgt_id, tgt_plusSwap, plusSwap_zip, zip_id_left, inv_plusAssoc_zip]; rotate_left; exact src_id A; exact src_plusSwap B C; try with_reducible rfl))
  rfl

def abG (f : G.Arr) : G.Cut :=
  ((Sheet.HasPlus.plus A B)).box C f.graph C.full

def acG (f : G.Arr) (U : G.Cut) : G.Cut :=
  (ac A B C).comap (((Sheet.HasPlus.plus A C)).box B f.graph U)

def bcG (f : G.Arr) (U : G.Cut) : G.Cut :=
  (A.plusAssoc B C).comap (A.box ((Sheet.HasPlus.plus B C)) U f.graph)

lemma ab_le (f) : abG A B C f ≤ ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full := box_le_full ..

lemma ac_le (f U) : acG A B C f U ≤ ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full := by
  unfold acG; exact (src_ac A B C) ▸ comap_le_full ..

lemma bc_le (f U) : bcG A B C f U ≤ ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full :=
  comap_le_full (A.plusAssoc B C) _

lemma mem_ab (hf : (Sheet.Arr.On f A B)) (hy : y ∈ B.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ abG A B C f ↔ f x = y := by
  rw [zip, abG, zip_mem_box (Ob.zip_memP ..) hz, and_iff_left hz,
    hf.zip_mem_graph hy]

lemma mem_ac (hf : (Sheet.Arr.On f A C)) {U} (hy : y ∈ B.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ acG A B C f U ↔ f x = z ∧ y ∈ U := by
  rw [acG, mem_comap, src_ac, and_iff_right (zip_memP ..), ac_zip, zip,
    zip_mem_box (Ob.zip_memP ..) hy, hf.zip_mem_graph hz]

lemma mem_bc (hf : (Sheet.Arr.On f B C)) {U} (hx : x ∈ A.full) (hz : z ∈ C.full) :
    zip A B C x y z ∈ bcG A B C f U ↔ x ∈ U ∧ f y = z := by
  rw [bcG, mem_comap, src_plusAssoc, and_iff_right (zip_memP ..), zip,
    plusAssoc_zip, zip_mem_box hx (Ob.zip_memP ..), hf.zip_mem_graph hz]

lemma sup_ab (hf : (Sheet.Arr.On f A B)) {U : G.Cut} (hu : U ≤ ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full)
    (h : ∀ x ∈ A.full, ∀ y ∈ B.full, ∃ z ∈ C.full, zip A B C x y z ∈ U) :
    abG A B C f ⊔ U = ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full := by
  refine le_antisymm (sup_le (ab_le ..) hu) (fun a ha => ?_)
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C ha
  obtain ⟨t,ht,hw⟩ := h x hx y hy
  refine Cut.mem_sup.mpr ⟨zip A B C 0 0 (z-t), ?_, _, hw, ?_⟩
  · exact (mem_ab A B C hf B.full.zero_mem (C.full.sub_mem hz ht)).mpr (map_zero _)
  · rw [← zip_add, zero_add, zero_add, sub_add_cancel]

lemma sup_pair (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g A C)) :
    abG A B C f ⊔ acG A B C g B.full = ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full :=
  sup_ab A B C hf (ac_le ..) fun x _ _ hy =>
    ⟨_, hg.apply_mem x, (mem_ac A B C hg hy (hg.apply_mem x)).mpr ⟨rfl, hy⟩⟩

lemma inf_pair (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g A C)) :
    abG A B C f ⊓ acG A B C g B.full =
      (A.plusAssoc B C).comap (f.pair g).graph := by
  apply Cut.ext_zip (inf_le_left.trans (ab_le ..)) (comap_le_full (A.plusAssoc B C) _)
  intro a ha z hz
  obtain ⟨x,-,y,hy,rfl⟩ := Ob.exists_zip ha
  rw [Cut.mem_inf, mem_comap, src_plusAssoc, and_iff_right (Ob.zip_memP ..),
    plusAssoc_zip, (hf.pair hg).zip_mem_graph (Ob.zip_memP ..), hf.pair_apply hg,
    zip_eq_iff (hf.apply_mem x) (hg.apply_mem x) hy hz, ← zip,
    mem_ab _ _ _ hf hy hz, mem_ac _ _ _ hg hy hz, and_iff_left hy]

lemma sup_comp (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g B C)) :
    abG A B C f ⊔ bcG A B C g A.full = ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus A B))) C)).full :=
  sup_ab A B C hf (bc_le ..) fun _ hx y _ =>
    ⟨_, hg.apply_mem y, (mem_bc A B C hg hx (hg.apply_mem y)).mpr ⟨hx, rfl⟩⟩

lemma proj_comp (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g B C)) :
    (((Sheet.HasPlus.plus A C)).fst B).map ((ac A B C).map (abG A B C f ⊓ bcG A B C g A.full)) =
      ((Sheet.Arr.comp g f)).graph := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, h, rfl⟩, rfl⟩
    obtain ⟨h₁,h₂⟩ := Cut.mem_inf.mp h
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C (ab_le A B C f h₁)
    rw [ac_zip, zip, fst_zip, id_zipP, (hg.comp hf).zip_mem_graph hz, comp_apply]
    rw [mem_ab _ _ _ hf hy hz] at h₁
    rw [mem_bc _ _ _ hg hx hz] at h₂
    exact h₁.symm ▸ h₂.2
  · intro a ha
    obtain ⟨x,hx,z,hz,rfl⟩ := Ob.exists_zip ((hg.comp hf).graph_le_full ha)
    rw [(hg.comp hf).zip_mem_graph hz, comp_apply] at ha
    refine ⟨_, ⟨zip A B C x (f x) z, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact (mem_ab A B C hf (hf.apply_mem _) hz).mpr rfl
    · exact (mem_bc A B C hg hx hz).mpr ⟨hx, ha⟩
    · rw [ac_zip, zip, fst_zip, id_zipP]

lemma sec_comp (hf : (Sheet.Arr.On f A B)) (g) :
    (((Sheet.HasPlus.plus A C)).inr B).comap ((ac A B C).map (abG A B C f ⊓ bcG A B C g A.full)) = ⊥ := by
  apply bot_unique
  rintro y ⟨hy, a, h, e⟩
  obtain ⟨h₁,-⟩ := Cut.mem_inf.mp h
  obtain ⟨x,hx,b,hb,z,hz,rfl⟩ := exists_zip A B C (ab_le A B C f h₁)
  rw [ac_zip, zip, ← zip_zero_left,
    zip_eq_iff (Ob.zip_memP ..) hb (Cut.zero_mem _) hy, zip_eq_zero_iff hx hz] at e
  rw [mem_ab _ _ _ hf hb hz, e.1.1, map_zero, e.2] at h₁
  exact h₁.symm

lemma inf_copair (hf : (Sheet.Arr.On f A C)) (hg : (Sheet.Arr.On g B C)) :
    acG A B C f ⊥ ⊓ bcG A B C g ⊥ = ⊥ := by
  apply bot_unique
  intro a h
  obtain ⟨h₁,h₂⟩ := Cut.mem_inf.mp h
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := exists_zip A B C (ac_le _ _ _ _ _ h₁)
  rw [mem_ac _ _ _ hf hy hz, Cut.mem_bot] at h₁
  rw [mem_bc _ _ _ hg hx hz, Cut.mem_bot] at h₂
  rw [← h₁.1, h₂.1, h₁.2, map_zero, zip_zero]
  exact Cut.zero_mem _

lemma sup_copair (hf : (Sheet.Arr.On f A C)) (hg : (Sheet.Arr.On g B C)) :
    acG A B C f ⊥ ⊔ bcG A B C g ⊥ = (f.copair g).graph := by
  have e {x y z} (hz : z ∈ C.full) :
      zip A B C x y z ∈ (f.copair g).graph ↔ f x + g y = z := by
    (focus (rewrite [zip, (hf.copair hg).zip_mem_graph hz, copair_zip]; rotate_left; exact (on_iff.mp hf).left; exact (on_iff.mp hg).left; exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hg).right); try with_reducible rfl))
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro a ha
    obtain ⟨x,-,y,hy,z,hz,rfl⟩ := exists_zip A B C (ac_le _ _ _ _ _ ha)
    rw [mem_ac _ _ _ hf hy hz, Cut.mem_bot] at ha
    rw [e hz, ha.1, ha.2, map_zero, add_zero]
  · intro a ha
    obtain ⟨x,hx,y,-,z,hz,rfl⟩ := exists_zip A B C (bc_le _ _ _ _ _ ha)
    rw [mem_bc _ _ _ hg hx hz, Cut.mem_bot] at ha
    rw [e hz, ha.2, ha.1, map_zero, zero_add]
  · intro a ha
    obtain ⟨x,-,y,-,z,hz,rfl⟩ := exists_zip A B C ((hf.copair hg).graph_le_full ha)
    rw [e hz] at ha
    refine Cut.mem_sup.mpr ⟨zip A B C x 0 (f x), ?_, zip A B C 0 y (g y), ?_, ?_⟩
    · rw [mem_ac _ _ _ hf B.full.zero_mem (hf.apply_mem _)]
      exact ⟨rfl, Cut.zero_mem _⟩
    · rw [mem_bc _ _ _ hg A.full.zero_mem (hg.apply_mem _)]
      exact ⟨Cut.zero_mem _, rfl⟩
    · rw [← zip_add, add_zero, zero_add, ha]
end Triple
variable {S : Shell G} {c : Chart S ℝ} {A B C : S.F} {f g : G.Arr}
open Triple (ac abG acG bcG)
namespace Law
variable (hc : c.Law)

def triple (S : Shell G) (A B C : S.F) : S.F := S.plus (S.plus A B) C
include hc

lemma match_ac (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.Match (triple S A B C) (triple S A C B) (ac (S.η A) (S.η B) (S.η C)) :=
  ((hc.match_assoc a b z).trans hc (hc.match_swap23 a b z)).trans hc
    ((hc.match_assoc a z b).inv hc)

lemma box_reads {L R : G.Ob} {X Y : G.Cut} (hL : S.η A = L) (hR : S.η B = R)
    (hx : c.Reg A X) (hy : c.Reg B Y) :
    c.Reg (S.plus A B) (L.box R X Y) ∧
    c.deg (S.plus A B) (L.box R X Y) = c.deg A X + c.deg B Y := by
  subst L R
  exact ⟨hc.box hx hy, hc.deg_box hx hy⟩

lemma ab_reads (hf : c.Rational A B f) (z : S.Ok C) :
    c.Reg (triple S A B C) (abG (S.η A) (S.η B) (S.η C) f) ∧
    c.deg (triple S A B C) (abG (S.η A) (S.η B) (S.η C) f) =
      c.d A - c.pole A B f + c.d C := by
  obtain ⟨h,e⟩ := hc.box_reads (S.eta_plus ..) rfl hf.reg (hc.full z)
  rw [c.deg_graph] at e
  exact ⟨h,e⟩

lemma ac_reads {U} (hf : c.Rational A C f) (hu : c.Reg B U) :
    c.Reg (triple S A B C) (acG (S.η A) (S.η B) (S.η C) f U) ∧
    c.deg (triple S A B C) (acG (S.η A) (S.η B) (S.η C) f U) =
      c.d A - c.pole A C f + c.deg B U := by
  obtain ⟨h,e⟩ := hc.box_reads (S.eta_plus ..) rfl hf.reg hu
  rw [c.deg_graph] at e
  have m := hc.match_ac hf.ok_src (hc.ok hu) hf.ok_tgt
  exact ⟨m.comap hc h, (m.deg_comap hc h).trans e⟩

lemma bc_reads {U} (hf : c.Rational B C f) (hu : c.Reg A U) :
    c.Reg (triple S A B C) (bcG (S.η A) (S.η B) (S.η C) f U) ∧
    c.deg (triple S A B C) (bcG (S.η A) (S.η B) (S.η C) f U) =
      c.deg A U + (c.d B - c.pole B C f) := by
  obtain ⟨h,e⟩ := hc.box_reads rfl (S.eta_plus ..) hu hf.reg
  rw [c.deg_graph] at e
  have m := hc.match_assoc (hc.ok hu) hf.ok_src hf.ok_tgt
  exact ⟨m.comap hc h, (m.deg_comap hc h).trans e⟩

lemma deg_triple (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.deg (triple S A B C) ((Sheet.HasPlus.plus (((Sheet.HasPlus.plus (S.η A) (S.η B)))) (S.η C))).full =
      c.d A + c.d B + c.d C := by
  rw [triple, ← S.eta_plus A B, ← S.eta_plus, ← d,
    hc.d_plus (S.ok_plus a b) z, hc.d_plus a b]
end Law
namespace Rational

lemma copair_aux (hc : c.Law) (hf : c.Rational A C f) (hg : c.Rational B C g) :
    c.Rational (S.plus A B) C (f.copair g) ∧
    c.pole (S.plus A B) C (f.copair g) ≤ c.pole A C f + c.pole B C g := by
  obtain ⟨hx,ex⟩ := hc.ac_reads hf (hc.bot hg.ok_src)
  obtain ⟨hy,ey⟩ := hc.bc_reads hg (hc.bot hf.ok_src)
  have ab := S.ok_plus hf.ok_src hg.ok_src
  constructor
  · refine ⟨ab, hf.ok_tgt, ?_, ?_⟩
    · rw [S.eta_plus]
      exact hf.on.copair hg.on
    · rw [← Triple.sup_copair _ _ _ hf.on hg.on]
      exact hc.sup hx hy
  · have h := hc.supermod hx hy
    rw [ex, ey, hc.deg_bot hf.ok_src, hc.deg_bot hg.ok_src,
      Triple.inf_copair _ _ _ hf.on hg.on, hc.deg_bot (hc.ok hx),
      Triple.sup_copair _ _ _ hf.on hg.on, Law.triple, c.deg_graph,
      hc.d_plus hf.ok_src hg.ok_src] at h
    linear_combination h

lemma pair_aux (hc : c.Law) (hf : c.Rational A B f) (hg : c.Rational A C g) :
    c.Rational A (S.plus B C) (f.pair g) ∧
    c.pole A (S.plus B C) (f.pair g) ≤ c.pole A B f + c.pole A C g := by
  obtain ⟨hx,ex⟩ := hc.ab_reads hf hg.ok_tgt
  obtain ⟨hy,ey⟩ := hc.ac_reads hg (hc.full hf.ok_tgt)
  have on : (Sheet.Arr.On (f.pair g) (S.η A) (S.η (S.plus B C))) := by
    rw [S.eta_plus]
    exact hf.on.pair hg.on
  have m := hc.match_assoc hf.ok_src hf.ok_tgt hg.ok_tgt
  have reg : c.Reg (S.plus A (S.plus B C)) (f.pair g).graph := by
    apply (m.reg_comap_iff (by rw [S.eta_plus]; exact on.graph_le_full)).mp
    rw [← Triple.inf_pair _ _ _ hf.on hg.on]
    exact hc.inf hx hy
  refine ⟨⟨hf.ok_src, S.ok_plus hf.ok_tgt hg.ok_tgt, on, reg⟩, ?_⟩
  have h := hc.supermod hx hy
  rw [ex, ey, ← d, Triple.sup_pair _ _ _ hf.on hg.on,
    hc.deg_triple hf.ok_src hf.ok_tgt hg.ok_tgt,
    Triple.inf_pair _ _ _ hf.on hg.on, Law.triple, m.deg_comap hc reg, c.deg_graph] at h
  linear_combination h

lemma comp_aux (hc : c.Law) (hf : c.Rational A B f) (hg : c.Rational B C g) :
    c.Rational A C ((Sheet.Arr.comp g f)) ∧ c.pole A C ((Sheet.Arr.comp g f)) ≤ c.pole A B f + c.pole B C g := by
  obtain ⟨hx,ex⟩ := hc.ab_reads hf hg.ok_tgt
  obtain ⟨hy,ey⟩ := hc.bc_reads hg (hc.full hf.ok_src)
  have hi := hc.inf hx hy
  have h := hc.supermod hx hy
  rw [ex, ey, ← d, Triple.sup_comp _ _ _ hf.on hg.on,
    hc.deg_triple hf.ok_src hf.ok_tgt hg.ok_tgt] at h
  have m := hc.match_ac hf.ok_src hf.ok_tgt hg.ok_tgt
  have j := hc.separate_right (S.ok_plus hf.ok_src hg.ok_tgt) hf.ok_tgt (m.map hc hi)
  rw [S.eta_plus, Triple.proj_comp _ _ _ hf.on hg.on,
    Triple.sec_comp _ _ _ hf.on,
    c.deg_graph, hc.deg_bot hf.ok_tgt] at j
  refine ⟨⟨hf.ok_src, hg.ok_tgt, hg.on.comp hf.on, j.1⟩, ?_⟩
  rw [← m.eq hi, Law.triple] at h
  linear_combination h + j.2.2

theorem pair (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A C g) :
    c.Rational A (S.plus B C) (f.pair g) :=
  (pair_aux hc hf hg).1

theorem pole_pair (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A C g) :
    c.pole A (S.plus B C) (f.pair g) ≤ c.pole A B f + c.pole A C g :=
  (pair_aux hc hf hg).2

theorem copair (hf : c.Rational A C f) (hc : c.Law) (hg : c.Rational B C g) :
    c.Rational (S.plus A B) C (f.copair g) :=
  (copair_aux hc hf hg).1

theorem pole_copair (hf : c.Rational A C f) (hc : c.Law) (hg : c.Rational B C g) :
    c.pole (S.plus A B) C (f.copair g) ≤ c.pole A C f + c.pole B C g :=
  (copair_aux hc hf hg).2

theorem comp (hg : c.Rational B C g) (hc : c.Law) (hf : c.Rational A B f) :
    c.Rational A C ((Sheet.Arr.comp g f)) :=
  (comp_aux hc hf hg).1

theorem pole_comp (hg : c.Rational B C g) (hc : c.Law) (hf : c.Rational A B f) :
    c.pole A C ((Sheet.Arr.comp g f)) ≤ c.pole A B f + c.pole B C g :=
  (comp_aux hc hf hg).2
end Rational
namespace Integral

theorem pair (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A C g) :
    c.Integral A (S.plus B C) (f.pair g) := by
  obtain ⟨h, le⟩ := Rational.pair_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

theorem copair (hf : c.Integral A C f) (hc : c.Law) (hg : c.Integral B C g) :
    c.Integral (S.plus A B) C (f.copair g) := by
  obtain ⟨h, le⟩ := Rational.copair_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le

theorem comp (hg : c.Integral B C g) (hc : c.Law) (hf : c.Integral A B f) :
    c.Integral A C ((Sheet.Arr.comp g f)) := by
  obtain ⟨h, le⟩ := Rational.comp_aux hc hf.toRational hg.toRational
  apply h.integral_of_nonpos hc
  rwa [hf.pole_eq, hg.pole_eq, zero_add] at le
end Integral
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
end
end
end

-- C09.Chart.Additive.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
open Sheet Sheet.Ob Sheet.Arr
variable {G : Sheet} {S : Shell G} {c : Chart S ℝ} {A B C D : S.F}
    {f g : G.Arr}

theorem Rational.inv (hf : c.Rational A B f) (hc : c.Law) (hi : f.Iso) :
    c.Rational B A f.inv := by
  have := hf.on
  refine ⟨hf.ok_tgt, hf.ok_src, by exact on_iff.mpr ⟨Eq.trans (src_inv f) (on_iff.mp this).right, Eq.trans (tgt_inv f) (on_iff.mp this).left⟩, ?_⟩
  rw [← hf.on.map_plusSwap_graph hi]
  exact (hc.match_swap hf.ok_src hf.ok_tgt).map hc hf.reg

theorem Rational.pole_inv (hf : c.Rational A B f) (hc : c.Law) (hi : f.Iso) :
    c.pole B A f.inv = c.pole A B f + c.d B - c.d A := by
  rw [pole, ← hf.on.map_plusSwap_graph hi,
    (hc.match_swap hf.ok_src hf.ok_tgt).eq hf.reg, c.deg_graph]
  abel
namespace Isom
variable (hf : c.Isom A B f) (hc : c.Law)
include hf hc

theorem inv : c.Isom B A f.inv := by
  have rat := hf.toRational
  have hi : c.Integral B A f.inv :=
    ⟨rat.inv hc hf.iso, by rw [rat.pole_inv hc hf.iso,
      hf.pole_eq, zero_add, hf.d_eq hc, sub_self]⟩
  exact hi.isom hc hf.iso.inv (hf.d_eq hc).ge

theorem comp (hg : c.Isom C A g) : c.Isom C B ((Sheet.Arr.comp f g)) :=
  (hf.toIntegral.comp hc hg.toIntegral).isom hc
    (hf.iso.comp hg.iso (hg.on.tgt.trans hf.on.src.symm))
    ((hf.d_eq hc).trans (hg.d_eq hc)).le
end Isom

theorem Integral.isom_of_inv (hf : c.Integral A B f) (hc : c.Law)
    (hi : f.Iso) (hi' : c.Integral B A f.inv) :
    c.Isom A B f :=
  hf.isom hc hi (hi'.d_le hc hi.inv)
namespace Law
variable (hc : c.Law)
include hc

theorem integral_zero (a : S.Ok A) (b : S.Ok B) :
    c.Integral A B ((S.η A).zero (S.η B)) := by
  have e : ((S.η A).zero (S.η B)).graph =
      (S.η A).box (S.η B) (S.η A).full ⊥ := by
    (focus (rewrite [graph, src_zero, pair_zero_right, comp_id, tgt_id, im_inl]; rotate_left; exact Eq.trans (src_inl (S.η A).id.tgt (S.η B)) (tgt_id (S.η A)); try with_reducible rfl))
  refine ⟨⟨a, b, by exact on_iff.mpr ⟨src_zero (S.η A) (S.η B), tgt_zero (S.η A) (S.η B)⟩, e.symm ▸ hc.box (hc.full a) (hc.bot b)⟩, ?_⟩
  rw [pole, e, hc.deg_box (hc.full a) (hc.bot b), hc.deg_bot b, add_zero, d, sub_self]

theorem tight_zero (a : S.Ok A) (b : S.Ok B) :
    c.Tight A B ((S.η A).zero (S.η B)) :=
  ⟨hc.integral_zero a b, by rw [ker_zero, im_zero, hc.deg_bot b, add_zero]; rfl⟩

theorem integral_inl (a : S.Ok A) (b : S.Ok B) :
    c.Integral A (S.plus A B) ((S.η A).inl (S.η B)) := by
  simpa [pair_zero_right] using (hc.integral_id a).pair hc (hc.integral_zero a b)

theorem integral_inr (a : S.Ok A) (b : S.Ok B) :
    c.Integral B (S.plus A B) ((S.η A).inr (S.η B)) := by
  simpa [pair_zero_left] using (hc.integral_zero b a).pair hc (hc.integral_id b)

theorem integral_fst (a : S.Ok A) (b : S.Ok B) :
    c.Integral (S.plus A B) A ((S.η A).fst (S.η B)) := by
  simpa [copair_zero_right] using (hc.integral_id a).copair hc (hc.integral_zero b a)

theorem integral_snd (a : S.Ok A) (b : S.Ok B) :
    c.Integral (S.plus A B) B ((S.η A).snd (S.η B)) := by
  simpa [copair_zero_left] using (hc.integral_zero a b).copair hc (hc.integral_id b)
end Law
namespace Integral

theorem tight_section (hf : c.Integral A B f) (hc : c.Law)
    (hg : c.Integral B A g) (e : (Sheet.Arr.comp g f) = (S.η A).id) :
    c.Tight A B f := by
  apply hf.tight_mono hc (mono_of_left_inv (g := g) (by rw [e, hf.on.src]))
  have h := hg.deg_map hc (hf.im hc)
  rw [← im_comp, e, im_id, ← map_comap, ← ker_comp, e, ker_id, Arr.map_bot,
    hc.deg_bot hg.ok_src, zero_add] at h
  · exact h
  · exact hf.on.tgt.trans hg.on.src.symm

theorem tight_retraction (hg : c.Integral B A g) (hc : c.Law)
    (hf : c.Integral A B f) (e : (Sheet.Arr.comp g f) = (S.η A).id) :
    c.Tight B A g := by
  have := hf.on
  have := hg.on
  apply hg.tight_epi hc (epi_of_right_inv (g := f) (by rw [e, hg.on.tgt]))
  have m : f.Mono := mono_of_left_inv (g := g) (by rw [e, hf.on.src])
  have d := (hf.tight_section hc hg e).deg_im_mono hc m
  have join := comap_map g f.im
  (focus (rewrite [← im_comp, e, im_id, comap_full, inf_eq_left.mpr (by (expose_names; exact le_trans (im_le_full f) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ g.src.full) (on_iff.mp this_1).right) (congrArg (fun x => (S.η B).full ≤ x) join)) (Eq.mpr (congrArg (LE.le (S.η B).full) (Eq.trans (Eq.symm join) (congrArg (fun x => x.full) (on_iff.mp this).left))) (le_refl (S.η B).full))))), hg.on.src] at join; rotate_left; exact (on_iff.mp this).right; try with_reducible rfl))
  have h := hc.supermod (hf.im hc) (hg.ker hc)
  (focus (rewrite [← map_comap, ← ker_comp, e, ker_id, Arr.map_bot, hc.deg_bot hg.ok_src, zero_add, sup_comm, ← join, d, add_comm] at h; rotate_left; (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (on_iff.mp this).left)); try with_reducible rfl))
  exact h
end Integral
namespace Law
variable (hc : c.Law)
include hc

theorem tight_inl (a : S.Ok A) (b : S.Ok B) :
    c.Tight A (S.plus A B) ((S.η A).inl (S.η B)) :=
  (hc.integral_inl a b).tight_section hc (hc.integral_fst a b) (fst_inl ..)

theorem tight_inr (a : S.Ok A) (b : S.Ok B) :
    c.Tight B (S.plus A B) ((S.η A).inr (S.η B)) :=
  (hc.integral_inr a b).tight_section hc (hc.integral_snd a b) (snd_inr ..)

theorem tight_fst (a : S.Ok A) (b : S.Ok B) :
    c.Tight (S.plus A B) A ((S.η A).fst (S.η B)) :=
  (hc.integral_fst a b).tight_retraction hc (hc.integral_inl a b) (fst_inl ..)

theorem tight_snd (a : S.Ok A) (b : S.Ok B) :
    c.Tight (S.plus A B) B ((S.η A).snd (S.η B)) :=
  (hc.integral_snd a b).tight_retraction hc (hc.integral_inr a b) (snd_inr ..)

theorem isom_plusSwap (a : S.Ok A) (b : S.Ok B) :
    c.Isom (S.plus A B) (S.plus B A) ((S.η A).plusSwap (S.η B)) :=
  ((hc.integral_snd a b).pair hc (hc.integral_fst a b)).isom hc (iso_plusSwap ..)
    ((hc.match_swap a b).d_eq hc).le

theorem isom_plusAssoc (a : S.Ok A) (b : S.Ok B) (z : S.Ok C) :
    c.Isom (S.plus (S.plus A B) C) (S.plus A (S.plus B C))
      ((S.η A).plusAssoc (S.η B) (S.η C)) := by
  have h := hc.integral_fst (S.ok_plus a b) z
  have k := hc.integral_snd (S.ok_plus a b) z
  rw [S.eta_plus] at h k
  exact (((hc.integral_fst a b).comp hc h).pair hc
    (((hc.integral_snd a b).comp hc h).pair hc k)).isom hc (iso_plusAssoc ..)
      ((hc.match_assoc a b z).d_eq hc).le
end Law
namespace Rational

theorem pole_post (hf : c.Rational A B f) (hc : c.Law)
    (hg : c.Integral B C g) :
    c.pole A C ((Sheet.Arr.comp g f)) ≤ c.pole A B f := by
  simpa only [hg.pole_eq, add_zero] using hg.pole_comp hc hf

theorem pole_pre (hf : c.Rational A B f) (hc : c.Law)
    (hg : c.Integral C A g) :
    c.pole C B ((Sheet.Arr.comp f g)) ≤ c.pole A B f := by
  simpa only [hg.pole_eq, zero_add] using hf.pole_comp hc hg.toRational

private theorem plus_aux (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.Rational (S.plus A C) (S.plus B D) ((Sheet.HasPlus.plus f g)) ∧
    c.pole (S.plus A C) (S.plus B D) ((Sheet.HasPlus.plus f g)) ≤ c.pole A B f + c.pole C D g := by
  rw [plus_eq_pair, hf.on.src, hg.on.src]
  have i := hc.integral_fst hf.ok_src hg.ok_src
  have j := hc.integral_snd hf.ok_src hg.ok_src
  obtain ⟨h, le⟩ := pair_aux hc (hf.comp hc i.toRational) (hg.comp hc j.toRational)
  exact ⟨h, le.trans (add_le_add (hf.pole_pre hc i) (hg.pole_pre hc j))⟩

theorem plus (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.Rational (S.plus A C) (S.plus B D) ((Sheet.HasPlus.plus f g)) :=
  (hf.plus_aux hc hg).1

theorem pole_plus_le (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational C D g) :
    c.pole (S.plus A C) (S.plus B D) ((Sheet.HasPlus.plus f g)) ≤ c.pole A B f + c.pole C D g :=
  (hf.plus_aux hc hg).2

private theorem add_aux (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f + g) ∧ c.pole A B (f + g) ≤ c.pole A B f + c.pole A B g := by
  have i := hc.integral_id hf.ok_tgt
  have j := i.copair hc i
  have e : (Sheet.Arr.comp ((S.η B).id.copair (S.η B).id) (f.pair g)) = f + g := by
    have := hf.on
    have := hg.on
    (focus (rewrite [copair_pair, id_comp, id_comp]; rotate_left; exact (on_iff.mp this).right; (expose_names; exact (on_iff.mp this_1).right); (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (src_id (S.η B)))); exact Eq.trans (on_iff.mp this).right (Eq.symm (src_id (S.η B))); try with_reducible rfl))
  rw [← e]
  obtain ⟨h, le⟩ := pair_aux hc hf hg
  exact ⟨j.toRational.comp hc h, (h.pole_post hc j).trans le⟩

theorem add (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f + g) :=
  (hf.add_aux hc hg).1

theorem pole_add (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.pole A B (f + g) ≤ c.pole A B f + c.pole A B g :=
  (hf.add_aux hc hg).2
end Rational
namespace Integral

theorem plus (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral C D g) :
    c.Integral (S.plus A C) (S.plus B D) ((Sheet.HasPlus.plus f g)) := by
  obtain ⟨h, le⟩ := hf.toRational.plus_aux hc hg.toRational
  rw [hf.pole_eq, hg.pole_eq, zero_add] at le
  exact h.integral_of_nonpos hc le

theorem add (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A B g) :
    c.Integral A B (f + g) := by
  obtain ⟨h, le⟩ := hf.toRational.add_aux hc hg.toRational
  rw [hf.pole_eq, hg.pole_eq, zero_add] at le
  exact h.integral_of_nonpos hc le

theorem shear (hf : c.Integral A B f) (hc : c.Law) :
    c.Isom (S.plus A B) (S.plus A B) f.shear := by
  suffices h : c.Integral (S.plus A B) (S.plus A B) f.shear from
    h.isom hc f.iso_shear le_rfl
  rw [Arr.shear, hf.on.src, hf.on.tgt]
  exact (hc.integral_fst hf.ok_src hf.ok_tgt).pair hc (hf.copair hc (hc.integral_id hf.ok_tgt))
end Integral

theorem Law.integral_of_shear (hc : c.Law) (a : S.Ok A) (b : S.Ok B)
    (on : (Sheet.Arr.On f (S.η A) (S.η B)))
    (h : c.Match (S.plus A B) (S.plus A B) f.shear) :
    c.Integral A B f := by
  have src := hc.box (hc.full a) (hc.bot b)
  have δ := h.eq src
  have tgt := h.map hc src
  rw [on.map_shear] at δ tgt
  exact ⟨⟨a,b,on,tgt⟩, by
    rw [pole, δ, hc.deg_box (hc.full a) (hc.bot b),
      hc.deg_bot b, add_zero, d, sub_self]⟩

theorem Integral.neg (hf : c.Integral A B f) (hc : c.Law) : c.Integral A B (-f) := by
  apply hc.integral_of_shear hf.ok_src hf.ok_tgt
  · have := hf.on
    exact on_iff.mpr ⟨Eq.trans (src_neg f) (on_iff.mp this).left, Eq.trans (tgt_neg f) (on_iff.mp this).right⟩
  · rw [← inv_shear]
    exact ((hf.shear hc).inv hc).toMatch hc

theorem Integral.sub (hf : c.Integral A B f) (hc : c.Law) (hg : c.Integral A B g) :
    c.Integral A B (f - g) :=
  hf.add hc (hg.neg hc)
namespace Rational

private theorem neg_aux (hf : c.Rational A B f) (hc : c.Law) :
    c.Rational A B (-f) ∧ c.pole A B (-f) ≤ c.pole A B f := by
  have i := (hc.integral_id hf.ok_tgt).neg hc
  have e : (Sheet.Arr.comp ((-(S.η B).id)) f) = -f := by
    rw [Arr.neg_comp, id_comp hf.on.tgt]
  rw [← e]
  exact ⟨i.toRational.comp hc hf, hf.pole_post hc i⟩

theorem neg (hf : c.Rational A B f) (hc : c.Law) : c.Rational A B (-f) :=
  (hf.neg_aux hc).1

theorem pole_neg (hf : c.Rational A B f) (hc : c.Law) :
    c.pole A B (-f) = c.pole A B f := by
  have h := ((hf.neg hc).neg_aux hc).2
  have e : - -f = f := Arr.ext rfl rfl fun x => neg_neg _
  rw [e] at h
  exact (hf.neg_aux hc).2.antisymm h

theorem sub (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.Rational A B (f - g) :=
  hf.add hc (hg.neg hc)

theorem pole_sub (hf : c.Rational A B f) (hc : c.Law) (hg : c.Rational A B g) :
    c.pole A B (f - g) ≤ c.pole A B f + c.pole A B g :=
  (hf.pole_add hc (hg.neg hc)).trans_eq (congrArg _ (hg.pole_neg hc))
end Rational

theorem Tight.plus (hf : c.Tight A B f) (hc : c.Law) (hg : c.Tight C D g) :
    c.Tight (S.plus A C) (S.plus B D) ((Sheet.HasPlus.plus f g)) := by
  refine ⟨hf.toIntegral.plus hc hg.toIntegral, ?_⟩
  rw [ker_plusP, im_plusP, hf.on.src, hf.on.tgt, hg.on.src, hg.on.tgt,
    hc.deg_box (hf.ker hc) (hg.ker hc), hc.deg_box (hf.im hc) (hg.im hc),
    hc.d_plus hf.ok_src hg.ok_src, add_add_add_comm, hf.deg_ker_im, hg.deg_ker_im]

theorem Isom.plus (hf : c.Isom A B f) (hc : c.Law) (hg : c.Isom C D g) :
    c.Isom (S.plus A C) (S.plus B D) ((Sheet.HasPlus.plus f g)) :=
  ⟨hf.toTight.plus hc hg.toTight, hf.iso.plus hg.iso⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Chart
end
end
end
