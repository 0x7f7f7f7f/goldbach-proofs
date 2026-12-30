import Conjectures.Bsd.PortErStripZeroFree.L004

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Classes/Countable.lean
section
noncomputable section
namespace GaussianFoundations.Class
open Lin.Sub
variable {L : Lin} {ι : Type} [Finite ι] {P Q C : Class L} {X : L.Sub ι} {G : Type*} {σ : G → Type} [∀ g, Finite (σ g)] {A : ∀ g, L.Sub (σ g)}

@[simp] theorem reindex_iff (P : Class L) {κ : Type} [Finite κ] {e : ι ≃ κ} : P (X.reindex e) ↔ P X :=
  ⟨fun h => by simpa using P.reindex (e := e.symm) h, P.reindex⟩

abbrev Members (P : Class L) : Type := Σ n, {X : L.Sub (Fin n) // P X}

theorem gen_members (P : Class L) : (gen fun X : P.Members => X.2.1) = P :=
  (gen_le.2 fun X => X.2.2).antisymm fun ι _ X h =>
    (reindex_iff _).1 (gen_self (fun X : P.Members => X.2.1) ⟨_, X.reindex (Finite.equivFin ι), P.reindex h⟩)

def IsCountable (P : Class L) : Prop := ∀ (ι : Type) [Finite ι], {X : L.Sub ι | P X}.Countable

theorem IsCountable.mono (c : Q.IsCountable) (l : P ≤ Q) : P.IsCountable := fun ι _ => (c ι).mono fun _ h => l h
theorem IsCountable.members (c : P.IsCountable) : Countable P.Members :=
  have : ∀ n, Countable {X : L.Sub (Fin n) // P X} := fun n => (c (Fin n)).to_subtype
  inferInstance

private def stage (A : ∀ g, L.Sub (σ g)) : ℕ → ∀ (ι : Type) [Finite ι], Set (L.Sub ι)
  | 0, ι, _ => insert ⊤ (⋃ g, .range fun f : Mat ι (σ g) => (A g).comap f)
  | n + 1, ι, _ => .image2 (· ⊓ ·) (stage A n ι) (stage A n ι) ∪ ⋃ m,
    .image2 Lin.Sub.map .univ (stage A n (Fin m)) ∪ .image2 Lin.Sub.comap .univ (stage A n (Fin m))

theorem isCountable_gen [Countable G] (A : ∀ g, L.Sub (σ g)) : (gen A).IsCountable := by
  have c n : ∀ (ι : Type) [Finite ι], (stage A n ι).Countable := by
    induction n with
    | zero => exact fun ι _ => (Set.countable_iUnion fun _ => Set.countable_range _).insert _
    | succ n h => exact fun ι _ => ((h ι).image2 (h ι) _).union <| Set.countable_iUnion fun _ =>
        (Set.countable_univ.image2 (h _) _).union (Set.countable_univ.image2 (h _) _)
  have m (ι : Type) [Finite ι] : Monotone (stage A · ι) := monotone_nat_of_le_succ fun n X h => .inl ⟨X, h, X, h, inf_idem X⟩
  refine fun ι _ => (Set.countable_iUnion (c · ι)).mono fun X h => Set.mem_iUnion.2 ?_
  rw [← reindex_refl X]
  refine gen_induction (p := fun {ι} _ X => ∀ (κ : Type) [Finite κ] (e : ι ≃ κ), ∃ n, X.reindex e ∈ stage A n κ) h
    (fun _ _ _ => ⟨0, .inl rfl⟩) (fun g _ _ e => ⟨0, .inr (Set.mem_iUnion_of_mem g ⟨_, rfl⟩)⟩) ?_ ?_ ?_ ι _
  · intro _ _ X Y _ _ a b κ _ e
    obtain ⟨i, a⟩ := a κ e
    obtain ⟨j, b⟩ := b κ e
    exact ⟨max i j + 1, .inl ⟨_, m κ (le_max_left ..) a, _, m κ (le_max_right ..) b, rfl⟩⟩
  · intro ι _ _ _ f X _ a κ _ e
    obtain ⟨i, a⟩ := a _ (Finite.equivFin ι)
    refine ⟨i + 1, .inr (Set.mem_iUnion_of_mem _ (.inl ⟨((Mat.pull e.symm).comp f).comp (.pull (Finite.equivFin ι)), trivial, _, a, ?_⟩))⟩
    simp only [reindex_eq_map, map_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp
  · intro _ ι _ _ f X _ a κ _ e
    obtain ⟨i, a⟩ := a _ (Finite.equivFin ι)
    refine ⟨i + 1, .inr (Set.mem_iUnion_of_mem _ (.inr ⟨((Mat.pull (Finite.equivFin ι).symm).comp f).comp (.pull e), trivial, _, a, ?_⟩))⟩
    apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem isCountable_iSup [Countable G] {P : G → Class L} (c : ∀ g, (P g).IsCountable) : (⨆ g, P g).IsCountable := by
  have := fun g => (c g).members
  refine (isCountable_gen fun X : Σ g, (P g).Members => X.2.2.1).mono (iSup_le fun g => (gen_members _).ge.trans (gen_le.2 fun X => ?_))
  exact gen_self (fun X : Σ g, (P g).Members => X.2.2.1) ⟨g, X⟩

theorem isCountable_bot : (⊥ : Class L).IsCountable := (isCountable_gen fun _ : Unit => (⊤ : L.Sub Unit)).mono bot_le
theorem IsCountable.sup (c : P.IsCountable) (c' : Q.IsCountable) : (P ⊔ Q).IsCountable :=
  sup_eq_iSup P Q ▸ isCountable_iSup (Bool.forall_bool.2 ⟨c', c⟩)
theorem IsCountable.adjoin [Countable G] (c : C.IsCountable) (A : ∀ g, L.Sub (σ g)) : (C.adjoin A).IsCountable := c.sup (isCountable_gen A)

theorem adjoin_isCountable (h : C.adjoin A X) : ∃ D ≤ C, D.IsCountable ∧ D.adjoin A X :=
  adjoin_induction (p := fun X => ∃ D ≤ C, D.IsCountable ∧ D.adjoin A X) h
    (fun X h => ⟨gen fun _ : Unit => X, gen_le.2 fun _ => h, isCountable_gen _, le_adjoin _ _ (gen_self (fun _ => X) ())⟩)
    (fun g => ⟨⊥, bot_le, isCountable_bot, adjoin_self _ A g⟩)
    (fun _ _ _ _ ⟨D, l, c, h⟩ ⟨E, l', c', h'⟩ =>
      ⟨D ⊔ E, sup_le l l', c.sup c', Class.inf _ (adjoin_mono le_sup_left h) (adjoin_mono le_sup_right h')⟩)
    (fun _ _ _ ⟨D, l, c, h⟩ => ⟨D, l, c, Class.map _ h⟩) fun _ _ _ ⟨D, l, c, h⟩ => ⟨D, l, c, Class.comap _ h⟩

variable [Ranked L]

theorem span_isCountable (h : C.span A X) : ∃ D ≤ C, D.IsCountable ∧ D.span A X := by
  obtain ⟨Y, h, t⟩ := closure_iff_seq.1 h
  choose D l c h using fun n => adjoin_isCountable (h n)
  exact ⟨⨆ n, D n, iSup_le l, isCountable_iSup c, closure_iff_seq.2 ⟨Y, fun n => adjoin_mono (le_iSup D n) (h n), t⟩⟩

theorem IsCountable.le_span (c : P.IsCountable) (h : P ≤ C.span A) : ∃ D ≤ C, D.IsCountable ∧ P ≤ D.span A := by
  have := c.members
  choose D l c h using fun X : P.Members => span_isCountable (h X.2.2)
  exact ⟨⨆ n, D n, iSup_le l, isCountable_iSup c, P.gen_members.ge.trans (gen_le.2 fun X => span_mono (le_iSup D X) (h X))⟩

theorem IsCountable.isSeparable (c : P.IsCountable) (ι : Type) [Finite ι] : TopologicalSpace.IsSeparable {X : L.Sub ι | P.closure X} :=
  (c ι).isSeparable.closure

theorem span_dense [TopologicalSpace G] {H : Type*} {e : H → G} {A : G → L.Sub ι} (d : DenseRange e) (c : Continuous A) :
    (C.span fun h => A (e h)) = C.span A :=
  (span_comp_le (A := A) e).antisymm <| span_le_span fun g =>
    d.induction_on (p := fun g => C.span (fun h => A (e h)) (A g)) g ((closed_span _ _ ι).preimage c) (C.span_self fun h => A (e h))

end GaussianFoundations.Class
end
end

-- Slopes/Morphism.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι κ μ ν α β : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] [Finite α] [Finite β]
  {X : L.Sub ι} {Z : L.Sub κ} {D D' : ι → L.Div} {E E' : κ → L.Div} {F : μ → L.Div} {G : ν → L.Div}

structure IsMor (D : ι → L.Div) (E : κ → L.Div) (R : L.Sub (ι ⊕ κ)) : Prop where
  bdl : Bdl R
  functional (y) : R.Rel 0 y → y = 0
  degree : deg D (R.map .fst) ≤ deg (Sum.elim D E) R

namespace IsMor
variable {R R' : L.Sub (ι ⊕ κ)} (m : IsMor D E R)
include m

theorem deg_eq : deg (Sum.elim D E) R = deg D (R.map .fst) :=
  m.degree.antisymm' <| deg_le_map .fst m.bdl fun x hx z => by
    rw [Mat.pull_app] at z
    rw [mem_iff_rel, z] at hx
    ext (i | i); exacts [congrFun z i, congrFun (m.functional _ hx) i]

theorem restrict (h : Bdl R') (l : R' ≤ R) : IsMor D E R' := by
  refine ⟨h, fun y r => m.functional y (l r), ?_⟩
  have e : R ⊓ (R'.map .fst).comap .fst = R' := le_antisymm (rel_le_iff.2 fun x y r => by
    obtain ⟨r, z, r'⟩ : R.Rel x y ∧ ∃ z, R'.Rel x z := by simpa only [rel_inf, rel_comap_fst, mem_map_fst] using r
    rwa [sub_eq_zero.1 (m.functional (y - z) (by simpa using r.sub (l r')))]) (le_inf l (map_le_iff.1 le_rfl))
  have := deg_fibre (.fst (D := D) (E := E)) m.bdl (Bdl.map (f := .fst) h)
  rw [e, sup_eq_left.2 (map_mono _ l)] at this; linarith [m.degree]

theorem fibre (h : Bdl X) (l : X ≤ R.map .fst) (hZ : Bdl Z) : deg D X + deg E Z ≤ deg D (X ⊓ R.relPreimage Z) + deg E (R.relImage X ⊔ Z) := by
  have k := m.restrict (Bdl.inf (Bdl.comap (f := .fst) h) m.bdl) inf_le_right
  have := deg_fibre (.snd (D := D) (E := E)) k.bdl hZ
  rwa [k.deg_eq, (k.restrict (Bdl.inf k.bdl (Bdl.comap hZ)) inf_le_left).deg_eq, show (X.comap .fst ⊓ R).map .fst = X by
    rw [inf_comm, map_inf_comap, inf_eq_right.2 l], show (X.comap .fst ⊓ R ⊓ Z.comap .snd).map .fst = X ⊓ R.relPreimage Z by
    rw [inf_assoc, inf_comm, map_inf_comap, inf_comm, inf_comm R]; rfl] at this

omit m in
theorem comp {S : L.Sub (κ ⊕ μ)} (n : IsMor E F S) (m : IsMor D E R) : IsMor D F (S.relComp R) := by
  wlog l : ∀ x y, R.Rel x y → ∃ z, S.Rel y z generalizing R
  · convert this (m.restrict (R' := R ⊓ (S.map .fst).comap .snd) (Bdl.inf m.bdl (Bdl.comap (Bdl.map n.bdl))) inf_le_left)
      (by simp only [rel_inf, rel_comap_snd, mem_map_fst]; grind) using 1
    exact rel_ext (by simp only [rel_relComp, rel_inf, rel_comap_snd, mem_map_fst]; grind)
  refine ⟨Bdl.relComp n.bdl m.bdl, by simp only [rel_relComp]; grind [m.functional, n.functional], ?_⟩
  let g : Mat ((ι ⊕ κ) ⊕ (κ ⊕ μ)) κ := Mat.fst.comp .snd - Mat.snd.comp .fst
  have mem v : v ∈ R.prod S ⊓ ker g ↔ ∃ x y z, R.Rel x y ∧ S.Rel y z ∧ v = Sum.elim (Sum.elim x y) (Sum.elim y z) := by
    constructor
    · intro h
      have e k : v (.inr (.inl k)) = v (.inl (.inr k)) := by simp_all [g, funext_iff, sub_eq_zero]
      exact ⟨_, _, fun k => v (.inr (.inr k)), mem_iff_rel.1 (mem_prod.1 h.1).1, by simpa only [e] using mem_iff_rel.1 (mem_prod.1 h.1).2,
        by simp [funext_iff, e]⟩
    · rintro ⟨x, y, z, r, s, rfl⟩; exact ⟨mem_prod.2 ⟨r, s⟩, by simp [g]⟩
  have b := Bdl.prod m.bdl n.bdl
  have h1 := deg_exact (f := g) (D := Sum.elim (Sum.elim D E) (Sum.elim E F)) (.sub (.comp .fst .snd) (.comp .snd .fst)) b
  have h2 := deg_le_map (f := .prod .fst .snd) (D := Sum.elim (Sum.elim D E) (Sum.elim E F)) (X := R.prod S ⊓ ker g)
    (.pair (.comp .fst .fst) (.comp .snd .snd)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) fun v hv e => by
      obtain ⟨x, y, z, r, s, rfl⟩ := (mem v).1 hv
      obtain ⟨rfl, rfl⟩ : x = 0 ∧ z = 0 := by simpa [funext_iff] using e
      simp [m.functional y r]
  have e1 : (R.prod S).map g = S.map .fst := by
    refine le_antisymm (map_le_iff.2 fun v h => ?_) fun _ ⟨v, h, e⟩ => ⟨Sum.elim 0 v, by simpa using h, by simp [g, ← e, funext_iff]⟩
    rw [mem_comap, Mat.sub_app, Mat.comp_app, Mat.comp_app]
    exact sub_mem (mem_map_of_mem _ h.2) (mem_map_fst.2 ((mem_map_snd.1 (mem_map_of_mem (X := R) _ h.1)).elim fun _ => l _ _))
  have e2 : (R.prod S ⊓ ker g).map (.prod .fst .snd) = S.relComp R := by
    refine le_antisymm (map_le_iff.2 fun v hv => ?_) (rel_le_iff.2 fun x z h => ?_)
    · obtain ⟨x, y, z, r, s, rfl⟩ := (mem v).1 hv
      rw [mem_comap, mem_iff_rel]; simpa using ⟨y, r, s⟩
    · obtain ⟨y, r, s⟩ := rel_relComp.1 h
      exact ⟨_, (mem _).2 ⟨x, y, z, r, s, rfl⟩, by simp⟩
  rw [deg_prod _ _ m.bdl n.bdl, e1] at h1
  rw [e2] at h2
  rw [show (S.relComp R).map .fst = R.map .fst by apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_map_fst, rel_relComp]; grind]
  linarith [m.degree, n.degree]

theorem add_const (V : L.Div) : IsMor (fun i => D i + V) (fun k => E k + V) R := by
  refine ⟨m.bdl, m.functional, ?_⟩
  have := rk_map_fst_add R
  rw [← relImage_bot, show R.relImage ⊥ = ⊥ from le_bot_iff.1 fun y h => m.functional y (by simpa using h), rk_bot, add_zero] at this
  rw [show Sum.elim (fun i => D i + V) (fun k => E k + V) = fun p => Sum.elim D E p + V by funext p; cases p <;> rfl, deg_add_const, deg_add_const,
    m.deg_eq, this]

end IsMor

theorem isMor_of_neutral {R : L.Sub (ι ⊕ κ)} (n : Neutral R) (h : ∀ y, R.Rel 0 y → y = 0) : IsMor 0 0 R :=
  ⟨n.1, h, by simp [n.2, (Neutral.map n).2]⟩

def Lin.Map.Mor (f : L.Map ι κ) (D : ι → L.Div) (E : κ → L.Div) : Prop := IsMor D E f.graph

namespace Lin.Map
variable {f f' : L.Map ι κ}

theorem mor_iff : f.Mor D E ↔ Bdl f.graph ∧ deg D ⊤ ≤ deg (Sum.elim D E) f.graph :=
  ⟨fun m => ⟨m.bdl, by simpa using m.degree⟩, fun h => ⟨h.1, by simp, by simpa using h.2⟩⟩

theorem mor_zero_iff : f.Mor 0 0 ↔ Neutral f.graph := by simp [mor_iff, neutral_iff_le]

namespace Mor

theorem bundle_graph₃ (m : f.Mor D E) : Bdl f.graph := IsMor.bdl m
theorem deg_eq (m : f.Mor D E) : deg (Sum.elim D E) f.graph = deg D ⊤ := by simpa using IsMor.deg_eq m
theorem congr (m : f.Mor D E) (e : ∀ x, f x = f' x) : f'.Mor D E := ext e ▸ m

theorem ofMat {f : Mat ι κ} (i : f.Integral D E) : (ofMat f : L.Map ι κ).Mor D E := by
  refine mor_iff.2 ⟨by simp [graph_ofMat], (deg_le_map (.pair (.refl D) i) Bdl.top fun x _ z => ?_).trans_eq ?_⟩
  · simp_all [funext_iff]
  · congr 1; refine rel_ext fun x y => ?_
    rw [rel_graph]; simp [Sub.Rel, Sum.elim_eq_iff]

theorem comp {g : L.Map κ μ} (n : g.Mor E F) (m : f.Mor D E) : (g.comp f).Mor D F := by rw [Mor, graph_comp]; exact IsMor.comp n m
theorem mul {f g : L.Map ι ι} {D''} (n : g.Mor D' D'') (m : f.Mor D D') : (g * f).Mor D D'' := n.comp m
theorem one (l : ∀ i, D i ≤ D' i) : (1 : L.Map ι ι).Mor D D' := (ofMat (.one l)).congr (by simp)
theorem zero : (0 : L.Map ι κ).Mor D E := (ofMat .zero).congr (by simp)
theorem mono (m : f.Mor D E) (l : ∀ i, D' i ≤ D i) (l' : ∀ k, E k ≤ E' k) : f.Mor D' E' := (one l').comp (m.comp (one l))
theorem add_const (m : f.Mor D E) (V : L.Div) : f.Mor (fun i => D i + V) fun k => E k + V := IsMor.add_const m V

theorem prod {g : L.Map μ ν} (m : f.Mor D E) (n : g.Mor F G) : (f.prod g).Mor (Sum.elim D F) (Sum.elim E G) := by
  have b := Bdl.prod m.bundle_graph₃ n.bundle_graph₃
  rw [mor_iff, show (f.prod g).graph = (f.graph.prod g.graph).reindex (.sumSumSumComm ι κ μ ν) by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_graph, funext_iff],
    deg_reindex _ _ b, ← prod_top, deg_prod _ _ Bdl.top Bdl.top, ← m.deg_eq, ← n.deg_eq, ← deg_prod _ _ m.bundle_graph₃ n.bundle_graph₃]
  refine ⟨Bdl.reindex b, le_of_eq ?_⟩
  congr 1; funext p; rcases p with (_ | _) | _ | _ <;> rfl

theorem pi {f : α → L.Map ι κ} {D : α × ι → L.Div} {E : α × κ → L.Div} (m : ∀ a, (f a).Mor (fun i => D (a, i)) fun k => E (a, k)) :
    (pi f).Mor D E := by
  have := Fintype.ofFinite α
  have b := Bdl.pi fun a => (m a).bundle_graph₃
  rw [mor_iff, show (Map.pi f).graph = (Sub.pi fun a => (f a).graph).reindex (.prodSumDistrib α ι κ) by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_graph, funext_iff],
    deg_reindex _ _ b, ← pi_top, deg_pi _ fun _ => Bdl.top, deg_pi _ fun a => (m a).bundle_graph₃]
  refine ⟨Bdl.reindex b, Finset.sum_le_sum fun a _ => (m a).deg_eq.ge.trans_eq ?_⟩
  congr 1; funext p; cases p <;> rfl

theorem pair {g : L.Map ι μ} (m : f.Mor D E) (n : g.Mor D F) : (f.pair g).Mor D (Sum.elim E F) := (m.prod n).comp (ofMat (.pair (.refl D) (.refl D)))
theorem copair {g : L.Map μ κ} (m : f.Mor D E) (n : g.Mor F E) : (f.copair g).Mor (Sum.elim D F) E := (ofMat (.add .fst .snd)).comp (m.prod n)
theorem add (m : f.Mor D E) (n : f'.Mor D E) : (f + f').Mor D E := ((ofMat (.add .fst .snd)).comp (m.pair n)).congr (by simp)
theorem sub (m : f.Mor D E) (n : f'.Mor D E) : (f - f').Mor D E := ((ofMat (.sub .fst .snd)).comp (m.pair n)).congr (by simp)
theorem neg (m : f.Mor D E) : (-f).Mor D E := by simpa using zero.sub m
theorem sum {σ : Type*} {s : Finset σ} {f : σ → L.Map ι κ} (m : ∀ a ∈ s, (f a).Mor D E) : (∑ a ∈ s, f a).Mor D E :=
  Finset.sum_induction f (Mor · D E) (fun _ _ => add) zero m

theorem tuple {f : α → L.Map ι κ} {E : α × κ → L.Div} (m : ∀ a, (f a).Mor D fun k => E (a, k)) : (tuple f).Mor D E :=
  ((pi (D := fun p => D p.2) m).comp (ofMat (.pull (e := Prod.snd) fun _ => le_rfl))).congr (by simp)

theorem cotuple {f : α → L.Map ι κ} {D : α × ι → L.Div} (m : ∀ a, (f a).Mor (fun i => D (a, i)) E) : (cotuple f).Mor D E :=
  have := Fintype.ofFinite α
  (sum (s := .univ) fun a _ => (m a).comp (ofMat (.pull (e := (a, ·)) fun _ => le_rfl))).congr (by simp [funext_iff])

theorem matrix {f : β → α → L.Map ι κ} {D : α × ι → L.Div} {E : β × κ → L.Div} (m : ∀ b a, (f b a).Mor (fun i => D (a, i)) fun k => E (b, k)) :
    (matrix f).Mor D E := tuple fun b => cotuple (m b)

theorem of_entries [Fintype ι] {a : κ → ι → L.Map Unit Unit} (m : ∀ k i, (a k i).Mor (fun _ => D i) fun _ => E k)
    (e : ∀ x k, f x k = ∑ i, a k i (fun _ => x i) ()) : f.Mor D E :=
  ((ofMat (.pull (e := (·, ())) fun _ => le_rfl)).comp ((matrix (D := fun p => D p.1) (E := fun p => E p.1) m).comp
    (ofMat (.pull (e := Prod.fst) fun _ => le_rfl)))).congr (by simp [funext_iff, e])

theorem bundle_image (m : f.Mor D E) (h : Bdl X) : Bdl (f.image X) := Bdl.relImage m.bundle_graph₃ h
theorem bundle_preimage₂ (m : f.Mor D E) (h : Bdl Z) : Bdl (f.preimage Z) := Bdl.relPreimage m.bundle_graph₃ h

theorem fibre (m : f.Mor D E) (h : Bdl X) (hZ : Bdl Z) : deg D X + deg E Z ≤ deg D (X ⊓ f.preimage Z) + deg E (f.image X ⊔ Z) :=
  IsMor.fibre m h (by simp) hZ

theorem exact (m : f.Mor D E) (h : Bdl X) : deg D X ≤ deg D (X ⊓ f.ker) + deg E (f.image X) := by
  simpa only [deg_bot, add_zero, sup_bot_eq] using m.fibre h Bdl.bot

theorem deg_image {g : L.Map κ ι} (m : f.Mor D E) (n : g.Mor E D) (h : Bdl X) (e : ∀ x ∈ X, g (f x) = x) : deg E (f.image X) = deg D X := by
  have h1 := m.exact h
  have h2 := n.exact (m.bundle_image h)
  have := map_zero f; have := map_zero g; have := zero_mem X
  rw [show X ⊓ f.ker = ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp; grind, deg_bot] at h1
  rw [show f.image X ⊓ g.ker = ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp; grind, show g.image (f.image X) = X by apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_image]; grind, deg_bot] at h2
  linarith

end Mor

theorem ht_fibre (n : Neutral f.graph) (h : Bdl X) (hZ : Bdl Z) : ht (X ⊓ f.preimage Z) + ht (f.image X ⊔ Z) ≤ ht X + ht Z := by
  have := (mor_zero_iff.2 n).fibre h hZ
  simp only [deg_zero] at this; linarith

end Lin.Map

theorem ht_relImage_le {R : L.Sub (ι ⊕ κ)} (hR : Bdl R) (h : Bdl X) : ht (R.relImage X) ≤ ht X + ht R :=
  (ht_map_le _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).trans ((ht_inf_le (Bdl.comap h) hR).trans (add_le_add (ht_comap_le _ h) le_rfl))
theorem ht_relPreimage_le {R : L.Sub (ι ⊕ κ)} (hR : Bdl R) (h : Bdl Z) : ht (R.relPreimage Z) ≤ ht Z + ht R :=
  (ht_map_le _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).trans ((ht_inf_le (Bdl.comap h) hR).trans (add_le_add (ht_comap_le _ h) le_rfl))

end GaussianFoundations
end
end

-- Slopes/MorphismSlopes.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Z Z' : L.Sub κ} {D : ι → L.Div} {E : κ → L.Div}
  {f : L.Map ι κ} {R : L.Sub (ι ⊕ κ)}

protected theorem Lin.Map.Mor.hn (m : f.Mor D E) : HarderNarasimhanLattice.Mor (hn D) (hn E) f.image f.preimage := by
  refine ⟨f.gc, m.bundle_image, fun h h' => Bdl.inf h (m.bundle_preimage₂ h'), fun {X Z} _ _ => ?_, m.fibre⟩
  have := f.rk_exact (X ⊓ f.preimage Z)
  rw [show f.image (X ⊓ f.preimage Z) = f.image X ⊓ Z by apply GaussianFoundations.Lin.Sub.ext; intro; aesop, inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le)] at this
  linarith [f.rk_exact X, rk_sup_add_inf (f.image X) Z]

theorem image_step_le [Complete L] (n : Neutral f.graph) (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Z' Z) (l' : f.image X' ≤ Z') (l : f.image X ≤ Z) (a : ℝ) :
    f.image (step X' X a) ≤ step Z' Z a := (Lin.Map.mor_zero_iff.2 n).hn.step h h' l' l a

omit [Ranked L] [Degrees L] in
theorem Lin.Sub.relPreimage_relImage_eq (l : R.comap .inl ≤ X) (l' : X ≤ R.map .fst) : R.relPreimage (R.relImage X) = X := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [mem_relPreimage, mem_relImage]
  refine ⟨fun ⟨y, ⟨z, h, r⟩, r'⟩ => ?_, fun h => (mem_map_fst.1 (l' h)).imp fun y r => ⟨⟨x, h, r⟩, r⟩⟩
  simpa using add_mem (@l (x - z) (by rw [← relPreimage_bot]; simpa using r'.sub r)) h

theorem ht_relImage_eq (n : Neutral R) (h : Bdl X) (l : R.comap .inl ≤ X) (l' : X ≤ R.map .fst) : ht (R.relImage X) = ht X := by
  have := ht_relPreimage_le n.1 (Bdl.relImage n.1 h)
  rw [relPreimage_relImage_eq l l'] at this; linarith [ht_relImage_le n.1 h, n.2]

theorem scales_relImage (n : Neutral R) (h : IsSubbundlePair X' X) (l : R.comap .inl ≤ X') (l' : X ≤ R.map .fst) :
    HarderNarasimhanLattice.Scales (hn 0) (hn 0) X' X R.relImage 1 := by
  refine .of_surjective h zero_le_one (fun Y hY k k' => ⟨Bdl.relImage n.1 hY, relImage_mono le_rfl k, relImage_mono le_rfl k', ?_⟩) fun Z hZ k k' =>
    ⟨R.relPreimage Z, Bdl.relPreimage n.1 hZ, ?_, ?_, ?_⟩
  · simp [rk_relImage, ht_relImage_eq n, hY, h.1, l, l.trans k, k'.trans l', h.3.trans l']
  · rw [← relPreimage_relImage_eq l (h.3.trans l')]; exact relPreimage_mono le_rfl k
  · rw [← relPreimage_relImage_eq (l.trans h.3) l']; exact relPreimage_mono le_rfl k'
  · simpa using relPreimage_relImage_eq (R := R.relSymm) (X := Z)
      (by rw [← relPreimage_bot, relPreimage_relSymm]; exact (relImage_mono le_rfl bot_le).trans k)
      (by rw [← relPreimage_top, relPreimage_relSymm]; exact k'.trans (relImage_mono le_rfl le_top))

theorem alike_relImage (n : Neutral R) (h : IsSubbundlePair X' X) (l : R.comap .inl ≤ X') (l' : X ≤ R.map .fst) :
    Alike X' X (R.relImage X') (R.relImage X) 1 := (scales_relImage n h l l').toAlike

end GaussianFoundations
end
end

-- Sheaves/Construction/Tensor.lean
section
noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

namespace Build
variable {X X' : L.Sub ι} {Y Y' : L.Sub κ}

theorem map_tens_map (h : Indep X Y) (f : Mat ι μ) (g : Mat κ ν) : (X.tens Y).map (f.tens g) = (X.map f).tens (Y.map g) := by
  rw [GaussianFoundations.map_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), tens_map h, Lin.Sub.map_map, Mat.tens]

theorem tens_inf_ker (h : Indep X Y) (f : Mat ι μ) (g : Mat κ ν) : X.tens Y ⊓ ker (f.tens g) = (X ⊓ ker f).tens Y ⊔ X.tens (Y ⊓ ker g) := by
  refine (eq_of_le_of_rk_le (le_inf (sup_le (tens_mono inf_le_left le_rfl) (tens_mono le_rfl inf_le_left)) ?_) ?_).symm
  · rw [← map_le_iff, Lin.Sub.map_sup, map_tens_map (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), map_tens_map (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))]; simp [map_inf_comap]
  have := rk_exact (f.tens g) (X.tens Y)
  rw [map_tens_map h, rk_tens h, rk_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), eq_sub_of_add_eq' (rk_exact f X), eq_sub_of_add_eq' (rk_exact g Y)] at this
  rw [rk_tens_sup_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) inf_le_left inf_le_left]; linarith

end Build
open Build

namespace Pres
variable (p p' : Pres L ι) (q : Pres L κ) (r : Pres L μ)

abbrev tens : Pres L (ι × κ) :=
  ⟨p.κ × q.κ, fun k => p.V k.1 + q.V k.2, p.X.tens q.X, p.f.tens q.f, fun _ => add_nonneg (p.nonneg _) (q.nonneg _), Bdl.tens p.bdl q.bdl⟩

variable [Moves L]

theorem val_tens_comm : (p.tens q).val = (q.tens p).val.reindex (.prodComm κ ι) := by
  have : (sheaf (p.tens q).X ⊓ ideals (p.tens q).V) = (sheaf (q.tens p).X ⊓ ideals (q.tens p).V).reindex (.prodComm ..) := by
    apply GaussianFoundations.Lin.Sub.ext; intro; simp [sheaf_tens, p.bdl, q.bdl, add_comm]; tauto
  rw [val, this, map_reindex_eq, val, reindex_eq_map, Lin.Sub.map_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp; exact Mat.app_comm ..

theorem val_tens_assoc : (p.tens (q.tens r)).val = ((p.tens q).tens r).val.reindex (.prodAssoc ι κ μ) := by
  have : sheaf (p.tens (q.tens r)).X ⊓ ideals (p.tens (q.tens r)).V =
      (sheaf ((p.tens q).tens r).X ⊓ ideals ((p.tens q).tens r).V).reindex (.prodAssoc ..) := by
    rw [reindex_inf, ← sheaf_reindex _ ((p.tens q).tens r).bdl, tens_assoc]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [add_assoc]
  rw [val, this, map_reindex_eq, val, reindex_eq_map, Lin.Sub.map_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp

theorem val_map_tens (f : Mat ι μ) : ((p.map f).tens q).val = (p.tens q).val.map (f.left κ) := by
  simp only [val, Lin.Sub.map_map]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp

theorem val_sup_tens : ((p.sup p').tens q).val = (p.tens q).val ⊔ (p'.tens q).val := by
  have : sheaf ((p.sup p').tens q).X ⊓ ideals ((p.sup p').tens q).V =
      ((sheaf (p.tens q).X ⊓ ideals (p.tens q).V).prod (sheaf (p'.tens q).X ⊓ ideals (p'.tens q).V)).reindex (Equiv.sumProdDistrib ..).symm := by
    apply GaussianFoundations.Lin.Sub.ext; intro; simp [sheaf_tens, sheaf_prod, p.bdl, p'.bdl, q.bdl, Bdl.prod p.bdl p'.bdl, forall_and]; tauto
  rw [val, this, map_reindex_eq, val, val, ← map_copair_prod]; congr 1; apply GaussianFoundations.Mat.ext; intro _ _; simp

variable {p p' q}

theorem sat_val_tens (h : Indep p.X q.X) : sat (p.tens q).val = (sat p.val).tens (sat q.val) := by simp only [sat_val, map_tens_map h]

theorem height_val_tens (h : Indep p.X q.X) : height (p.tens q).val = rk (sat q.val) * height p.val + rk (sat p.val) * height q.val := by
  have ⟨S, a, b⟩ := h
  have a' : On S p.K := (On _).inf a (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  have b' : On Sᶜ q.K := (On _).inf b (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  have d {X Y} := World.deg_tens (S := S) (X := X) (Y := Y) (fun k => -p.V k) fun k => -q.V k
  simp only [height_val, sat_val, show (p.tens q).K = p.K.tens q.X ⊔ p.X.tens q.K from Build.tens_inf_ker h .., neg_add]
  rw [(World.slopes_tens (fun k => -p.V k) (fun k => -q.V k) a' a b' b p.bundle_presentation_subspace p.bdl q.bundle_presentation_subspace q.bdl inf_le_left inf_le_left).1,
    d a b p.bdl q.bdl, d a' b p.bundle_presentation_subspace q.bdl, d a b' p.bdl q.bundle_presentation_subspace, d a' b' p.bundle_presentation_subspace q.bundle_presentation_subspace, ← rk_exact p.f p.X, ← rk_exact q.f q.X]
  unfold K; ring

theorem val_tens_le (h : Indep p.X q.X) (h' : Indep p'.X q.X) : (p.tens q).val ≤ (p'.tens q).val ↔ p.val ≤ p'.val ∨ q.val = ⊥ := by
  by_cases n : q.val = ⊥
  · have : (p.tens q).val = ⊥ := by rw [← sat_eq_bot, sat_val_tens h, n]; simp
    simp [this, n]
  have n' := sat_eq_bot.not.2 n
  rw [or_iff_left n, le_iff_len, le_iff_len (F := p.val), sat_val_tens h, sat_val_tens h', tens_le_iff_left (apart h).indep (apart h').indep n']
  refine and_congr_right fun s => ?_
  rw [len, len, ← val_sup_tens, height_val_tens h', height_val_tens (p := p.sup p') ((GaussianFoundations.Apart _).prod h h'), val_sup, Hom.map_sup,
    sup_eq_right.2 s, add_sub_add_right_eq_sub, ← mul_sub, mul_eq_zero, rk_eq_zero, or_iff_right n']

theorem val_sheaf_tens {X : L.Sub ι} (b : Bdl X) (h : Indep X q.X) : (tens ⟨ι, fun _ => 0, X, 1, fun _ => le_rfl, b⟩ q).val = (sheaf X).tens q.val := by
  have Z : q.X.right ι ⊓ (X.left κ).comap (q.f.right ι) = X.tens q.X ⊔ (⊤ : L.Sub ι).tens q.K := by
    have l : q.X.right ι ≤ ((q.X.map q.f).right ι).comap (q.f.right ι) := map_le_iff.1 (right_map ..).ge
    rw [top_tens, right_inf, right_comap, right_bot, inf_comm _ (ker _), ← sup_inf_assoc_of_le _ (show X.tens q.X ≤ _ from inf_le_right),
      ← comap_map, ← tens_map h, Lin.Sub.tens, comap_inf]; order
  let r : Pres L (ι × κ) := ⟨ι × q.κ, fun k => q.V k.2, q.X.right ι ⊓ (X.left κ).comap (q.f.right ι), q.f.right ι, fun _ => q.nonneg _,
    Bdl.inf (Bdl.right q.bdl) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))⟩
  have e : r.val = (sheaf X).tens q.val := by
    simp only [val, r]
    rw [sheaf_inf (Bdl.right q.bdl) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_comap _ (Bdl.left b), inf_right_comm, map_inf_comap, Lin.Sub.tens, right_map, right_inf,
      sheaf_left b, sheaf_right q.bdl, inf_comm]
    congr 3; apply GaussianFoundations.Lin.Sub.ext; intro; simp
  have k : r.K = (⊤ : L.Sub ι).tens q.K := by
    rw [top_tens, right_inf, right_comap, right_bot]
    exact (inf_assoc ..).trans (congrArg _ (inf_eq_right.2 (comap_mono _ bot_le)))
  refine eq_of_le ?_ (by rw [sat_val_tens h]; simp [Lin.Sub.tens, b]) ?_
  · rw [← e]; simp only [val, r, zero_add, show (1 : Mat ι ι).tens q.f = q.f.right ι by apply GaussianFoundations.Mat.ext; intro _ _; simp]
    exact map_mono _ (inf_le_inf_right _ (sheaf_mono r.bdl (le_sup_left.trans Z.ge)))
  have ⟨S, o, o'⟩ := h
  have oK : On Sᶜ q.K := (On _).inf o' (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  have d {Y} := World.deg_tens (Y := Y) (fun _ => 0) (fun k => -q.V k) o
  have := (World.slopes_tens (fun _ => 0) (fun k => -q.V k) o (On _).top oK o' b Bdl.top q.bundle_presentation_subspace q.bdl le_top inf_le_left).1
  rw [d o' b q.bdl, d oK b q.bundle_presentation_subspace, ← Z, ← rk_exact q.f q.X] at this
  simp only [zero_add, show deg (fun _ => 0) X = -ht X by simp [deg, Degrees.vol_zero]] at this
  rw [height_val_tens h, ← e, r.height_val, k, q.height_val, q.sat_val]
  simp only [r, this]; simp [val, b]; linarith

end Pres

namespace Build
variable [Moves L] {F F' : L.Sheaf ι} {G : L.Sheaf κ} {H : L.Sheaf μ} {p : Pres L ι} {q : Pres L κ} {S : Set Site}

theorem exists_pres_indep {X : L.Sub κ} (b : Bdl X) (h : Apart F (sheaf X)) : ∃ p : Pres L ι, p.val = F ∧ Indep p.X X :=
  h.exists_pres_left.imp fun p => .imp_right (apart_sheaf_iff p.bdl b).1

theorem indep_prod {X : L.Sub ι} {Y : L.Sub κ} {Z : L.Sub μ} (h : Indep X (Y.prod Z)) : Indep X Y ∧ Indep X Z :=
  ⟨map_fst_prod Y Z ▸ Indep.symm ((GaussianFoundations.Apart X).map h.symm), map_snd_prod Y Z ▸ Indep.symm ((GaussianFoundations.Apart X).map h.symm)⟩

theorem apart_prod (h : Apart H (F.prod G)) : Apart F H ∧ Apart G H :=
  ⟨map_fst_prod F G ▸ (ApartFrom H).map h.symm, map_snd_prod F G ▸ (ApartFrom H).map h.symm⟩

theorem exists_pres_two (h : Apart F H) (h' : Apart G H) :
    ∃ (p : Pres L ι) (q : Pres L κ) (r : Pres L μ), p.val = F ∧ q.val = G ∧ r.val = H ∧ Indep p.X r.X ∧ Indep q.X r.X := by
  obtain ⟨r, e, a⟩ := Apart.exists_pres_left (F := H) (G := F.prod G) (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  obtain ⟨p, e', i⟩ := exists_pres_indep r.bdl (apart_prod a).1
  obtain ⟨q, e'', j⟩ := exists_pres_indep r.bdl (apart_prod a).2
  exact ⟨p, q, r, e', e'', e, i, j⟩

open Classical in
def mul (F : L.Sheaf ι) (G : L.Sheaf κ) : L.Sheaf (ι × κ) :=
  if h : Apart F G then (h.exists_pres.choose.tens h.exists_pres.choose_spec.choose).val else ⊥

theorem mul_of_not (h : ¬Apart F G) : mul F G = ⊥ := by simp [mul, h]

theorem mul_val (i : Indep p.X q.X) : mul p.val q.val = (p.tens q).val := by
  have left {ι κ : Type} [Finite ι] [Finite κ] {p p' : Pres L ι} {q : Pres L κ} (i : Indep p.X q.X) (i' : Indep p'.X q.X) (e : p.val = p'.val) :=
    ((Pres.val_tens_le i i').2 (.inl e.le)).antisymm ((Pres.val_tens_le i' i).2 (.inl e.ge))
  suffices ∀ (p' : Pres L ι) (q' : Pres L κ), p'.val = p.val ∧ q'.val = q.val ∧ Indep p'.X q'.X → (p'.tens q').val = (p.tens q).val from
    (dite_eq_left (Pres.apart i)).trans (this _ _ (Pres.apart i).exists_pres.choose_spec.choose_spec)
  rintro p' q' ⟨e, e', i'⟩
  have a := (apart_sheaf i).val_left
  have a' := e ▸ (apart_sheaf i').val_left
  obtain ⟨r, er, j⟩ := exists_pres_indep (F := p.val) (Bdl.prod q.bdl q'.bdl) (by rw [sheaf_prod q.bdl q'.bdl]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  obtain ⟨j, j'⟩ := indep_prod j
  rw [left i' j' (e.trans er.symm), r.val_tens_comm, left j'.symm j.symm e', ← r.val_tens_comm, left j i er]

theorem mul_swap (F : L.Sheaf ι) (G : L.Sheaf κ) : mul F G = (mul G F).reindex (.prodComm κ ι) := by
  by_cases h : Apart F G
  · obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, mul_val i.symm, p.val_tens_comm]
  · rw [mul_of_not h, mul_of_not (mt .symm h), reindex_bot]

theorem move_mul_eq (g) (F : L.Sheaf ι) (G : L.Sheaf κ) : move g (mul F G) = mul (move g F) (move g G) := by
  by_cases h : Apart F G
  · obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres
    rw [mul_val i, ← p.val_copy, ← q.val_copy, mul_val (i.perm g)]; simp [Pres.val]
  · simp [mul_of_not, h]

theorem mul_le (h : Apart F G) (h' : Apart F' G) : mul F G ≤ mul F' G ↔ F ≤ F' ∨ G = ⊥ := by
  obtain ⟨p, p', q, rfl, rfl, rfl, i, i'⟩ := exists_pres_two h h'
  rw [mul_val i, mul_val i', Pres.val_tens_le i i']

theorem sat_mul (h : Apart F G) : sat (mul F G) = (sat F).tens (sat G) := by
  obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, Pres.sat_val_tens i]

theorem of_ne_bot (n : mul F G ≠ ⊥) : Apart F G ∧ F ≠ ⊥ ∧ G ≠ ⊥ := by
  have h : Apart F G := not_imp_comm.1 mul_of_not n
  refine ⟨h, ?_, ?_⟩ <;> rintro rfl <;> exact n (sat_eq_bot.1 (by simp [-sat_eq_bot, sat_mul h]))

theorem apart_of_mul (n : mul F G ≠ ⊥) (a : Apart (mul F G) H) : Apart F H := by
  obtain ⟨h, -, nG⟩ := of_ne_bot n
  obtain ⟨A, B, -, cB, d, oF, oG⟩ := h.exists_countable
  obtain ⟨C, D, cC, -, d', o, oH⟩ := a.exists_countable
  have : Lies (B ∪ C) F := (lies_iff (cB.union cC)).2 fun g hg => by
    have fix := Lies.fixed oG fun s m => hg s (.inl m)
    have e := Lies.fixed o fun s m => hg s (.inr m)
    have h' := fix ▸ h.move g
    rw [move_mul_eq, fix] at e
    simpa only [le_antisymm_iff (a := mul ..), mul_le, h, h', nG, or_false, ← le_antisymm_iff (b := F)] using e
  exact Lies.apart (Lies.inter oF this) oH (by rw [Set.inter_union_distrib_left, d.inter_eq]; exact d'.mono_left (by simp))

theorem apart_three (n : mul (mul F G) H ≠ ⊥) : Apart F G ∧ Apart F H ∧ Apart G H := by
  obtain ⟨a, n, -⟩ := of_ne_bot n
  refine ⟨(of_ne_bot n).1, apart_of_mul n a, apart_of_mul (G := F) (fun e => n (by simp [mul_swap F, e])) ?_⟩
  rw [mul_swap]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left])))))))

theorem mul_mul (F : L.Sheaf ι) (G : L.Sheaf κ) (H : L.Sheaf μ) : mul F (mul G H) = (mul (mul F G) H).reindex (.prodAssoc ι κ μ) := by
  by_cases h : Apart F G ∧ Apart F H ∧ Apart G H
  swap
  · rw [not_imp_comm.1 apart_three h, mul_swap, not_imp_comm.1 apart_three fun k => h ⟨k.2.1.symm, k.2.2.symm, k.1⟩]; simp
  obtain ⟨a, b, c⟩ := h
  obtain ⟨r, rfl, d⟩ := Apart.exists_pres_left (F := H) (G := F.prod G) (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  obtain ⟨b, c⟩ := apart_prod d
  obtain ⟨q, rfl, d'⟩ := Apart.exists_pres_left (F := G) (G := F.prod (sheaf r.X)) (by (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  obtain ⟨a, c⟩ := apart_prod d'
  rw [apart_sheaf_iff r.bdl q.bdl, indep_comm] at c
  obtain ⟨p, rfl, i⟩ := exists_pres_indep (F := F) (Bdl.prod q.bdl r.bdl) (by rw [sheaf_prod q.bdl r.bdl]; (first | (with_reducible assumption) | (apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_left]) | (apply Sheaf.Apart.symm <;> apply Sheaf.Apart.of_mem <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Sheaf.Apart.mem <;> apply Sheaf.Apart.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2) [Sheaf.Apart.ideal_right]) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Sheaf.Lies.apart_compl, Sheaf.Lies.apart, Sheaf.lies_sheaf, disjoint_compl_left]))))))))
  obtain ⟨i, j⟩ := indep_prod i
  rw [mul_val i, mul_val c, mul_val (by dsimp only; (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), mul_val (by dsimp only; (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), Pres.val_tens_assoc]

variable (L) in
abbrev sheaves : Sheaves L where
  product := mul
  product_of_not_apart := mul_of_not
  product_comm := mul_swap
  product_assoc := mul_mul
  move_product := move_mul_eq
  sat_product := sat_mul
  height_product h := by obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, Pres.height_val_tens i]
  product_mono_left {_ _ _ _ F _ G} h' l := by
    by_cases h : Apart F G
    exacts [(mul_le h h').2 (.inl l), (mul_of_not h).trans_le bot_le]
  map_product f _ _ h := by
    obtain ⟨p, q, rfl, rfl, i⟩ := h.exists_pres; rw [mul_val i, ← p.val_map, mul_val (p := p.map f) i, p.val_map_tens]
  sheaf_product {ι _ _ _ X G} h := by
    by_cases b : Bdl X
    · obtain ⟨q, rfl, i⟩ := exists_pres_indep b h.symm
      rw [← Pres.val_sheaf_tens b i.symm, ← mul_val i.symm]; simp [Pres.val]
    · rw [sheaf_of_not_isBundle b, bot_tens]; exact by_contra fun n => (of_ne_bot n).2.1 rfl
  ideal_product {V V'} n n' := by
    have := mul_val (ι := Unit) (κ := Unit) (p := ⟨Unit, fun _ => V, ⊤, 1, fun _ => n, Bdl.top⟩) (q := ⟨Unit, fun _ => V', ⊤, 1, fun _ => n', Bdl.top⟩) .top_left
    simpa [Pres.val, show (1 : Mat Unit Unit).tens (1 : Mat Unit Unit) = 1 by apply GaussianFoundations.Mat.ext; intro _ _; simp] using this

end Build
end GaussianFoundations.Sheaf
end
end

-- Motives/GaloisMarks/Asymptotics.lean
section
namespace GaussianFoundations.Motives
open Filter Topology Real

def Moderate (f : ℕ → ℝ) : Prop := ∃ k : ℕ, ∀ᶠ j : ℕ in atTop, |f j| ≤ (j : ℝ) ^ k

def Tiny (f : ℕ → ℝ) : Prop := ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, |f j| ≤ ((j : ℝ) ^ k)⁻¹

def Far (j : ℕ) (ξ : ℝ) : Prop := log j ^ 4 ≤ ξ

variable {f g : ℕ → ℝ}

theorem eventually_cast_ge (c : ℝ) : ∀ᶠ j : ℕ in atTop, c ≤ j := tendsto_natCast_atTop_atTop.eventually_ge_atTop c

theorem eventually_log_ge (c : ℝ) : ∀ᶠ j : ℕ in atTop, c ≤ log j :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

namespace Far
variable {i j : ℕ} {ξ η : ℝ}

theorem nonneg (h : Far j ξ) : 0 ≤ ξ := le_trans (by positivity) h
theorem mono (h : Far j ξ) (k : ξ ≤ η) : Far j η := le_trans h k

theorem of_le (h : Far j ξ) (k : i ≤ j) : Far i ξ := by
  obtain rfl | hi := i.eq_zero_or_pos
  · simpa [Far] using h.nonneg
  · exact le_trans (by gcongr) h

end Far

namespace Moderate

theorem of_le (h : Moderate g) (k : ∀ᶠ j in atTop, |f j| ≤ g j) : Moderate f :=
  h.imp fun _ h => by filter_upwards [h, k] with j h k using k.trans ((le_abs_self _).trans h)

theorem const (c : ℝ) : Moderate fun _ => c := ⟨1, by simpa using eventually_cast_ge |c|⟩
theorem index : Moderate fun j => j := ⟨1, by simp⟩
protected theorem abs (h : Moderate f) : Moderate fun j => |f j| := by simpa [Moderate] using h
theorem neg (h : Moderate f) : Moderate fun j => -f j := by simpa [Moderate] using h

theorem mul (h : Moderate f) (k : Moderate g) : Moderate fun j => f j * g j := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k
  exact ⟨a + b, by filter_upwards [h, k] with j h k; rw [abs_mul, pow_add]; gcongr⟩

protected theorem max (h : Moderate f) (k : Moderate g) : Moderate fun j => max (f j) (g j) := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k
  refine ⟨a + b, ?_⟩
  filter_upwards [h, k, eventually_cast_ge 1] with j h k hj
  exact abs_max_le_max_abs_abs.trans (max_le (h.trans (pow_le_pow_right₀ hj (by omega))) (k.trans (pow_le_pow_right₀ hj (by omega))))

theorem add (h : Moderate f) (k : Moderate g) : Moderate fun j => f j + g j :=
  ((const 2).mul (h.abs.max k.abs)).of_le <| .of_forall fun j => by
    linarith [abs_add_le (f j) (g j), le_max_left |f j| |g j|, le_max_right |f j| |g j|]

theorem sub (h : Moderate f) (k : Moderate g) : Moderate fun j => f j - g j := h.add k.neg
theorem div (h : Moderate f) (k : Moderate fun j => (g j)⁻¹) : Moderate fun j => f j / g j := h.mul k

theorem pow (h : Moderate f) (n : ℕ) : Moderate fun j => f j ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul h

protected theorem sqrt (h : Moderate f) : Moderate fun j => √(f j) := ((const 1).add h.abs).of_le <| .of_forall fun j => by
  rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left (by positivity)]; nlinarith [le_abs_self (f j), abs_nonneg (f j)]

theorem log_index : Moderate fun j => log j := index.of_le <| .of_forall fun j => by
  rw [abs_of_nonneg (log_natCast_nonneg j)]; exact log_le_self j.cast_nonneg

theorem le_exp (h : Moderate f) {c : ℝ} (hc : 0 < c) : ∀ᶠ j in atTop, ∀ ξ, Far j ξ → f j ≤ exp (c * ξ) := by
  obtain ⟨k, h⟩ := h
  filter_upwards [h, eventually_log_ge 1, eventually_log_ge (k / c), eventually_gt_atTop 0] with j h h1 hk hj ξ hξ
  refine (le_abs_self _).trans (h.trans ?_)
  rw [← exp_log (x := (j : ℝ) ^ k) (by positivity), log_pow, exp_le_exp]
  have : log j ^ 2 ≤ ξ := le_trans (pow_le_pow_right₀ h1 (by norm_num)) hξ
  rw [div_le_iff₀ hc] at hk; nlinarith

end Moderate

namespace Tiny

theorem of_le (h : Tiny g) (k : ∀ᶠ j in atTop, |f j| ≤ g j) : Tiny f :=
  fun n => by filter_upwards [h n, k] with j h k using k.trans ((le_abs_self _).trans h)

theorem zero : Tiny fun _ => 0 := fun _ => by simp
protected theorem abs (h : Tiny f) : Tiny fun j => |f j| := by simpa [Tiny] using h
theorem neg (h : Tiny f) : Tiny fun j => -f j := by simpa [Tiny] using h
theorem toModerate (h : Tiny f) : Moderate f := ⟨0, by simpa using h 0⟩

theorem mul_right (h : Tiny f) (k : Moderate g) : Tiny fun j => f j * g j := fun n => by
  obtain ⟨a, k⟩ := k
  filter_upwards [h (n + a), k, eventually_gt_atTop 0] with j h k hj
  rw [abs_mul]; exact (mul_le_mul h k (abs_nonneg _) (by positivity)).trans_eq (by field_simp; ring)

theorem mul_left (h : Tiny f) (k : Moderate g) : Tiny fun j => g j * f j := by simpa [mul_comm] using h.mul_right k
theorem div (h : Tiny f) (k : Moderate fun j => (g j)⁻¹) : Tiny fun j => f j / g j := h.mul_right k

protected theorem max (h : Tiny f) (k : Tiny g) : Tiny fun j => max (f j) (g j) :=
  fun n => by filter_upwards [h n, k n] with j h k using abs_max_le_max_abs_abs.trans (max_le h k)

theorem add (h : Tiny f) (k : Tiny g) : Tiny fun j => f j + g j :=
  ((h.abs.max k.abs).mul_left (.const 2)).of_le <| .of_forall fun j => by
    linarith [abs_add_le (f j) (g j), le_max_left |f j| |g j|, le_max_right |f j| |g j|]

theorem sub (h : Tiny f) (k : Tiny g) : Tiny fun j => f j - g j := h.add k.neg

protected theorem rpow (h : Tiny f) {c : ℝ} (hc : 0 < c) : Tiny fun j => f j ^ c := fun n => by
  filter_upwards [h ⌈n / c⌉₊, eventually_cast_ge 1] with j h hj
  refine (abs_rpow_le_abs_rpow _ _).trans ((rpow_le_rpow (abs_nonneg _) h hc.le).trans ?_)
  rw [inv_rpow (by positivity), ← rpow_natCast_mul (by positivity), ← rpow_natCast]
  exact inv_anti₀ (by positivity) (rpow_le_rpow_of_exponent_le hj ((div_le_iff₀ hc).1 (Nat.le_ceil _)))

protected theorem sqrt (h : Tiny f) : Tiny fun j => √(f j) := by simpa only [sqrt_eq_rpow] using h.rpow one_half_pos
theorem pow (h : Tiny f) {n : ℕ} (hn : 0 < n) : Tiny fun j => f j ^ n := by simpa using h.rpow (c := n) (by positivity)

theorem tendsto (h : Tiny f) : Tendsto f atTop (𝓝 0) := squeeze_zero_norm' (by simpa using h 1) tendsto_inv_atTop_nhds_zero_nat

theorem eventually_le (h : Tiny f) {c : ℝ} (hc : 0 < c) : ∀ᶠ j in atTop, f j ≤ c := h.tendsto.eventually (ge_mem_nhds hc)

theorem le_inv (h : Tiny f) (k : Moderate g) : ∀ᶠ j in atTop, ∀ x > 0, x⁻¹ ≤ g j → f j ≤ x := by
  filter_upwards [(h.abs.mul_right k).eventually_le one_pos] with j h x hx hg
  exact (le_abs_self _).trans ((mul_inv_le_iff₀ hx).1 (le_trans (by gcongr) h) |>.trans_eq (one_mul x))

theorem exp_far {c : ℝ} (hc : 0 < c) : Tiny fun j => exp (-(c * log j ^ 4)) := fun n => by
  filter_upwards [(Moderate.index.pow n).le_exp hc, eventually_gt_atTop 0] with j h hj
  rw [abs_exp, exp_neg]; exact inv_anti₀ (by positivity) (h _ le_rfl)

end Tiny

theorem eventually_far {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : ∀ᶠ j : ℕ in atTop, Far j (c * (j : ℝ) ^ a) := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (4 : ℕ) ha).comp_tendsto tendsto_natCast_atTop_atTop).bound hc] with j h
  simpa [Far, abs_of_nonneg (log_natCast_nonneg j), abs_of_nonneg (rpow_nonneg j.cast_nonneg a)] using h

theorem Tiny.exp_neg (h : ∀ᶠ j in atTop, Far j (f j)) : Tiny fun j => exp (-f j) :=
  (Tiny.exp_far one_pos).of_le <| h.mono fun j h => by simpa [Far] using h

theorem Tiny.rpow_neg {ℓ c : ℝ} (hℓ : 1 < ℓ) (hc : 0 < c) : Tiny fun j => ℓ ^ (-(c * j)) := by
  simpa [rpow_def_of_pos (one_pos.trans hℓ), mul_assoc] using Tiny.exp_neg (eventually_far (mul_pos (log_pos hℓ) hc) one_pos)

theorem exists_tiny {P : ℕ → ℝ → Prop} (h : ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, P j ((j : ℝ) ^ k)⁻¹) :
    ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, 0 < ε j ∧ P j (ε j) := by
  classical
  refine ⟨fun j => ((j : ℝ) ^ Nat.findGreatest (fun k => P j ((j : ℝ) ^ k)⁻¹) j)⁻¹, fun k => ?_, ?_⟩
  · filter_upwards [h k, eventually_ge_atTop k, eventually_cast_ge 1] with j h hk hj
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hj (Nat.le_findGreatest hk h))
  · filter_upwards [h 0, eventually_gt_atTop 0] with j h hj
    exact ⟨by positivity, Nat.findGreatest_spec (P := fun k => P j ((j : ℝ) ^ k)⁻¹) j.zero_le h⟩

theorem Tiny.exists_tail (h : Tiny f) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, 0 ≤ ε j ∧ |f j| + ε (2 * j) = ε j := by
  have key (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, |f (2 ^ i * j)| ≤ ((j : ℝ) ^ k)⁻¹ / 2 / 2 ^ i := by
    filter_upwards [eventually_forall_ge_atTop.2 (h (k + 1)), eventually_cast_ge 2] with j h hj i
    refine (h _ (Nat.le_mul_of_pos_left _ (by positivity))).trans ?_
    rw [div_div, div_eq_mul_inv, ← mul_inv, pow_succ, mul_comm (2 : ℝ)]; push_cast; gcongr
    exact le_mul_of_one_le_left j.cast_nonneg (one_le_pow₀ one_le_two)
  have hs := (key 0).mono fun j h => (summable_geometric_two' _).of_nonneg_of_le (fun _ => abs_nonneg _) h
  refine ⟨fun j => ∑' i : ℕ, |f (2 ^ i * j)|, fun k => ?_, hs.mono fun j h => ⟨by positivity, ?_⟩⟩
  · filter_upwards [key k, hs] with j h s
    rw [abs_of_nonneg (by positivity)]; exact hasSum_le h s.hasSum (hasSum_geometric_two' _)
  · simp only; rw [h.tsum_eq_zero_add]; simp [pow_succ, mul_assoc]

theorem Tiny.sum_levels (h : Tiny f) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ n, ∑ i ∈ .range n, |f (2 ^ i * j)| ≤ ε j := by
  obtain ⟨ε, hε, k⟩ := h.exists_tail
  refine ⟨ε, hε, (eventually_forall_ge_atTop.2 k).mono fun j k n => ?_⟩
  have k i := k (2 ^ i * j) (Nat.le_mul_of_pos_left _ (by positivity))
  have : ∑ i ∈ .range n, |f (2 ^ i * j)| + ε (2 ^ n * j) = ε j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ', mul_assoc]; linarith [(k n).2]
  linarith [(k n).1]

example (h : Tiny f) (k : Moderate g) : Tiny fun j => √(8 * (f j + f j * (g j + 1) ^ 3)) + (j : ℝ) ^ 2 * f j ^ (1 / 4 : ℝ) + f j / 3 := by (repeat' with_reducible first | assumption | exact Tiny.zero | apply Tiny.add | apply Tiny.sub | apply Tiny.max | apply Tiny.sqrt | apply Tiny.abs | apply Tiny.neg | refine Tiny.rpow ?_ (by with_unfolding_all positivity) | refine Tiny.pow ?_ (by with_unfolding_all positivity) | (refine Tiny.mul_left ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.mul_right ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done) | (refine Tiny.div ?_ ?_; on_goal 2 => (repeat' with_reducible first | assumption | exact Moderate.const _ | exact Moderate.index | exact Moderate.log_index | apply Moderate.add | apply Moderate.sub | apply Moderate.mul | apply Moderate.pow | apply Moderate.max | apply Moderate.neg | apply Moderate.abs | apply Moderate.sqrt | apply Moderate.div); done))

end GaussianFoundations.Motives
end

-- Motives/Boxes/LevelErrors.lean
section
namespace GaussianFoundations.Motives
open Filter Real

theorem Tiny.levels {f : ℕ → ℝ} (h : Tiny f) : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ n ≥ j, ∀ Q : ℕ → ℝ → Prop, (∀ x ≥ 0, Q n x) →
    (∀ l ≥ j, ∀ m ≥ l, m ≤ 2 * l → m ≤ n → ∀ x y, Q m x → f l + x ≤ y → Q l y) → Q j (ε j) := by
  obtain ⟨ε, hε, k⟩ := h.exists_tail
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 k, eventually_gt_atTop 0] with j k hj n hn Q top step
  suffices ∀ d l, j ≤ l → n ≤ l + d → Q (min l n) (ε l) by simpa [hn] using this n j le_rfl (by omega)
  intro d
  induction d with
  | zero => exact fun l a b => by simpa [show n ≤ l from b] using top _ (k l a).1
  | succ d ih =>
    intro l a b
    obtain c | c := le_total n l
    · simpa [c] using top _ (k l a).1
    · rw [min_eq_left c]
      exact step l a _ (by omega) (by omega) (by omega) _ _ (ih (2 * l) (by omega) (by omega)) (by linarith [(k l a).2, le_abs_self (f l)])

theorem log_sq_mono {j n : ℕ} (h : j ≤ n) : log j ^ 2 ≤ log n ^ 2 := by
  obtain rfl | hj := j.eq_zero_or_pos
  · simpa using sq_nonneg (log n)
  · gcongr

theorem eventually_log_pow_le (C : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ j : ℕ in atTop, (log j ^ 2 + 2) ^ C ≤ c * √j := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (3 * C : ℕ) one_half_pos).comp_tendsto tendsto_natCast_atTop_atTop).bound hc,
    eventually_log_ge 2] with j h k
  simp only [Function.comp, rpow_natCast, ← sqrt_eq_rpow, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), pow_mul] at h
  exact le_trans (by gcongr; nlinarith) ((le_abs_self _).trans h)

end GaussianFoundations.Motives
end

-- Motives/Reductions/Diagonal.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Local
open Lin.Sub Lin.Map
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] (f : L.Map Unit Unit) (u w : (L.Map Unit Unit)ˣ) (X : L.Sub ι)

variable (ι) in
def diagMap : L.Map ι ι := (ofMat (.pull (·, ()))).comp ((f.right ι).comp (ofMat (.pull Prod.fst)))

theorem diagMap_apply (x : ι → L.M) : diagMap ι f x = fun i => f (fun _ => x i) () := by simp [diagMap]

@[simp] theorem diagMap_unit : diagMap Unit f = f := Lin.Map.ext fun _ => diagMap_apply ..
@[simp] theorem diagMap_one : diagMap ι (1 : L.Map Unit Unit) = 1 := Lin.Map.ext fun _ => by simp [diagMap_apply]
theorem diagMap_mul (g) (x : ι → L.M) : diagMap ι (f * g) x = diagMap ι f (diagMap ι g x) := by simp [diagMap_apply]
@[simp] theorem diagMap_inv_apply (x : ι → L.M) : diagMap ι u⁻¹.1 (diagMap ι u.1 x) = x := by simp [← diagMap_mul]
@[simp] theorem diagMap_apply_inv (x : ι → L.M) : diagMap ι u.1 (diagMap ι u⁻¹.1 x) = x := by simp [← diagMap_mul]

theorem diagMap_app (m : Mat ι κ) (x : ι → L.M) : diagMap κ f (m.app x) = m.app (diagMap ι f x) := by
  simp only [diagMap_apply]
  exact funext fun k => (m.app_natural (.mk' (fun a => f (fun _ => a) ()) fun a b => congrFun (map_add f (fun _ => a) fun _ => b) ()) x k).symm

theorem hasMap_diagMap {f : L.Map Unit Unit} {P : Class L} (h : P.HasMap f) : P.HasMap (diagMap ι f) :=
  .comp (.ofMat _) (h.right.comp (.ofMat _))

theorem onMap_diagMap (φ : Hom L L') : φ.onMap (diagMap ι f) = diagMap ι (φ.onMap f) := by simp [diagMap]

def diagHom : Hom L L := .mk' (fun X => (diagMap _ u⁻¹.1).preimage X) (fun _ _ => preimage_inf ..)
  (fun m X => Lin.Sub.ext fun y => by
    simp only [mem_preimage, mem_map]
    exact ⟨fun ⟨x, h, e⟩ => ⟨diagMap _ u.1 x, by simpa, by simp [← diagMap_app, e]⟩, fun ⟨x, h, e⟩ => ⟨_, h, by rw [← diagMap_app, e]⟩⟩)
  fun m X => by apply GaussianFoundations.Lin.Sub.ext; intro; simp [diagMap_app]

theorem mem_diagHom {u : (L.Map Unit Unit)ˣ} {X : L.Sub ι} {x} : x ∈ diagHom u X ↔ diagMap ι u⁻¹.1 x ∈ X := mem_preimage

theorem diagHom_eq : diagHom u X = (diagMap ι u.1).image X := Lin.Sub.ext fun y => by
  rw [mem_diagHom, mem_image]; exact ⟨fun h => ⟨_, h, by simp⟩, fun ⟨x, h, e⟩ => by simpa [← e]⟩

@[simp] theorem diagHom_one : diagHom 1 X = X := by simp [diagHom_eq]
theorem diagHom_mul : diagHom (u * w) X = diagHom u (diagHom w X) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_diagHom, diagMap_mul]

theorem image_diagMap_le (h : (f.graph.map .fst).tens X ≤ (f.graph.tens X).map (Mat.fst.left ι)) : (diagMap ι f).image X ≤ X := by
  refine image_le_iff.2 fun x m => ?_
  obtain ⟨z, hz, e⟩ := mem_map.1 (@h (fun p => x p.2) (by simpa))
  rw [mem_tens] at hz
  rw [mem_preimage, diagMap_apply]
  convert hz.2 (.inr ()) using 2 with i
  rw [← congrFun (mem_graph.1 (hz.1 i)) (), ← show z (.inl (), i) = x i by simpa using congrFun e ((), i)]

end GaussianFoundations.Motives.Local
end
end

-- Motives/ClassicalTheorems/SixExponentials.lean
section
namespace GaussianFoundations.Motives.Classic
open NumberField Complex Finset Matrix

theorem schwarz {r C : ℝ} (p : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) (s : Finset ℂ) {f : ℂ → ℂ} (d : Differentiable ℂ f)
    (zero : ∀ z ∈ s, ‖z‖ ≤ r ∧ f z = 0) (le : ∀ z, ‖z‖ = 5 * r → ‖f z‖ ≤ C) : 2 ^ #s * ‖f w‖ ≤ C := by
  induction s using Finset.cons_induction generalizing f C with
  | empty =>
    simpa using norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := 0) (r := 5 * r)) d.diffContOnCl
      (fun z m => le z (by simpa using Metric.frontier_ball_subset_sphere m)) (z := w) (subset_closure (by simp; linarith))
  | cons a s out ih =>
    obtain ⟨⟨ha, fa⟩, zero⟩ := (forall_mem_cons _ _).1 zero
    have e (z) : f z = (z - a) * dslope f a z := by simpa [fa] using (sub_smul_dslope f a z).symm
    have := ih (f := dslope f a) (C := C / (4 * r)) (differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 d.differentiableOn))
      (fun z m => ⟨(zero z m).1, by simpa [(zero z m).2, sub_eq_zero, ne_of_mem_of_not_mem m out] using (e z).symm⟩) fun z h => by
        rw [le_div_iff₀' (by positivity)]
        refine le_trans ?_ (le z h)
        rw [e z, norm_mul]; gcongr ?_ * _; linarith [norm_sub_norm_le z a]
    rw [le_div_iff₀' (by positivity)] at this
    grw [← this, e w, norm_mul, norm_sub_le, hw, ha, card_cons]
    exact le_of_eq (by ring)

variable {K : Type} [Field K] [NumberField K]

variable (K) in
theorem siegel : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), 0 < Fintype.card α →
    Fintype.card β = 4 * Fintype.card α → 1 ≤ A → (∀ k l, house (a k l : K) ≤ A) →
      ∃ ξ ≠ 0, a *ᵥ ξ = 0 ∧ ∀ l, house (ξ l : K) ≤ c * Fintype.card β * A := by
  classical
  obtain ⟨c, h⟩ : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ), a ≠ 0 → 0 < Fintype.card α →
      Fintype.card α < Fintype.card β → (∀ k l, house (a k l : K) ≤ A) → ∃ ξ ≠ 0, a *ᵥ ξ = 0 ∧
        ∀ l, house (ξ l : K) ≤ c * (c * Fintype.card β * A) ^ ((Fintype.card α : ℝ) / (Fintype.card β - Fintype.card α)) :=
    ⟨_, fun α β _ _ a A n p l h => house.exists_ne_zero_int_vec_house_le K a n p l rfl h rfl⟩
  refine ⟨(|c| + 1) ^ 2, fun α β _ _ a A p e one le => ?_⟩
  have c₁ : 1 ≤ |c| + 1 := by simp
  have big : 1 ≤ (|c| + 1) * Fintype.card β * A := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le c₁ (mod_cast by omega)) one
  rw [show (|c| + 1) ^ 2 * Fintype.card β * A = (|c| + 1) * ((|c| + 1) * Fintype.card β * A) by ring]
  obtain rfl | n := eq_or_ne a 0
  · have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
    exact ⟨1, one_ne_zero, by simp, fun l => le_trans (by simpa using (house_intCast (K := K) 1).le) (one_le_mul_of_one_le_of_one_le c₁ big)⟩
  obtain ⟨ξ, n, z, h⟩ := h α β a A n p (by omega) le
  refine ⟨ξ, n, z, fun l => (h l).trans ((le_abs_self _).trans ?_)⟩
  rw [show (Fintype.card α : ℝ) / (Fintype.card β - Fintype.card α) = 1 / 3 by rw [e]; push_cast; field_simp; norm_num, abs_mul]
  gcongr ?_ * ?_
  · simp
  refine (Real.abs_rpow_le_abs_rpow _ _).trans (le_trans ?_ (Real.rpow_le_self_of_one_le big (y := 1 / 3) (by norm_num)))
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (a := A) (by positivity)]; gcongr; simp

theorem liouville (σ : K →+* ℂ) {w : 𝓞 K} (n : w ≠ 0) : 1 ≤ ‖σ w‖ * house (w : K) ^ (Module.finrank ℚ K - 1) := by
  refine le_trans ?_ (norm_norm_le_norm_mul_house_pow _ σ)
  rw [← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.2 n)

theorem monomials {ι : Type} [Fintype ι] (α : ι → ℂ) (h : ∀ i, IsAlgebraic ℚ (α i)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (d : ℂ) (C : ℝ), d ≠ 0 ∧ 0 ≤ C ∧ ∀ (n : ℕ) (e : ι → ℕ), (∀ i, e i ≤ n) →
      ∃ w : 𝓞 K, σ w = d ^ n * ∏ i, α i ^ e i ∧ house (w : K) ≤ C ^ n := by
  obtain ⟨K, _, _, σ, a, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (a : ι → K), (fun i => σ (a i)) = α := by
    let K := IntermediateField.adjoin ℚ (Set.range α)
    have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 fun i => (h i).isIntegral)
    exact ⟨K, inferInstance, ⟨⟩, algebraMap K ℂ, fun i => ⟨α i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
  choose u v nz eq using fun i => IsFractionRing.div_surjective (A := 𝓞 K) (a i)
  replace nz (i) : σ (v i) ≠ 0 := by simpa using nonZeroDivisors.ne_zero (nz i)
  refine ⟨K, _, ‹_›, σ, ∏ i, σ (v i), ∏ i, max (house (u i : K)) (house (v i : K)), prod_ne_zero_iff.2 fun i _ => nz i,
    prod_nonneg fun i _ => le_max_of_le_left (house_nonneg _), fun n e le => ⟨∏ i, u i ^ e i * v i ^ (n - e i), ?_, ?_⟩⟩
  · simp only [map_prod, map_mul, map_pow, ← prod_pow, ← prod_mul_distrib, ← eq, map_div₀]
    exact prod_congr rfl fun i _ => by rw [pow_sub₀ _ (nz i) (le i), div_pow]; ring
  · simp only [house, map_prod, map_mul, map_pow, ← prod_pow]
    refine (Finset.norm_prod_le ..).trans ?_
    gcongr with i
    grw [← pow_mul_pow_sub (max ..) (le i), norm_mul_le, norm_pow_le, norm_pow_le]
    gcongr <;> simp

def point {k N : ℕ} (x : Fin k → ℂ) (a : Fin k → Fin N) : ℂ := ∑ i, (a i).1 * x i

theorem injective_point {k N : ℕ} {x : Fin k → ℂ} (h : LinearIndependent ℕ x) : (point (N := N) x).Injective := fun a b e =>
  funext fun i => Fin.ext (Fintype.linearIndependent_iffₛ.1 h (a ·) (b ·) (by simpa [point] using e) i)

theorem norm_point {k : ℕ} (x : Fin k → ℂ) : ∃ c > 0, ∀ {N M : ℕ} (a : Fin k → Fin N), N ≤ M + 1 → ‖point x a‖ ≤ M * c := by
  refine ⟨∑ i, ‖x i‖ + 1, by positivity, fun {N M} a l => le_trans (b := M * ∑ i, ‖x i‖) ?_ (by gcongr; simp)⟩
  rw [Finset.mul_sum]
  exact norm_sum_le_of_le _ fun i _ => by rw [norm_mul, Complex.norm_natCast]; gcongr; omega

variable {x : Fin 2 → ℂ} {y : Fin 3 → ℂ}

theorem eq_zero_of_exp (hy : LinearIndependent ℕ y) {u : ℂ} (h : ∀ j, exp (u * y j) = 1) : u = 0 := by
  choose n e using fun j => exp_eq_one_iff.1 (h j)
  by_contra ne
  have t (n : ℤ) : (n.toNat : ℂ) = n + (-n).toNat := by norm_cast; omega
  have := Fintype.linearIndependent_iffₛ.1 hy ![(n 1).toNat, (-n 0).toNat, 0] ![(-n 1).toNat, (n 0).toNat, 0]
    (mul_left_cancel₀ ne (by simp only [Fin.sum_univ_three, Matrix.cons_val, nsmul_eq_mul, t (n _)]; linear_combination n 1 * e 0 - n 0 * e 1)) 1
  exact hy.ne_zero 0 (by simpa [show n 0 = 0 by simp only [Matrix.cons_val] at this; omega, ne] using e 0)

theorem eq_zero_of_boxes (hy : LinearIndependent ℕ y) {β : Type} [Fintype β] {u c : β → ℂ} (inj : u.Injective) {N : ℕ}
    (h : ∀ M ≥ N, ∀ m : Fin 3 → Fin M, ∑ a, c a * exp (u a * point y m) = 0) (a) : c a = 0 := by
  let χ (a) : Multiplicative (Fin 3 → ℕ) →* ℂ := ⟨⟨fun m => exp (u a * ∑ j, m.toAdd j * y j), by simp⟩,
    by simp [add_mul, mul_add, sum_add_distrib, Complex.exp_add]⟩
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ fun a b e => ?_) c (funext fun m => ?_) a
  · refine inj (sub_eq_zero.1 (eq_zero_of_exp hy fun j => ?_))
    simpa [χ, Pi.single_apply, sub_mul, Complex.exp_sub, div_eq_one_iff_eq] using congr($e (.ofAdd (Pi.single j 1)))
  · obtain ⟨M, l⟩ := Finite.exists_le m.toAdd
    simpa [χ, point] using h (M + N + 1) (by omega) fun j => ⟨m.toAdd j, by have := l j; omega⟩

theorem six_exponentials (hx : LinearIndependent ℕ x) (hy : LinearIndependent ℕ y) : ¬∀ i j, IsAlgebraic ℚ (exp (x i * y j)) := fun alg => by
  obtain ⟨K, _, _, σ, d, C, d₀, C₀, mono⟩ := monomials (fun i : Fin 2 × Fin 3 => exp (x i.1 * y i.2)) fun _ => alg _ _
  obtain ⟨c, solve⟩ := siegel K
  obtain ⟨X, X₀, hX⟩ := norm_point x
  obtain ⟨Y, Y₀, hY⟩ := norm_point y
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (max 2 <| max c <| max C <| max ‖d‖ (Real.exp (5 * X * Y))) one_lt_two
  replace hb := hb.le
  generalize eB : (2 : ℝ) ^ b = B at hb
  simp only [max_le_iff] at hb
  obtain ⟨B₂, Bc, BC, Bd, Be⟩ := hb
  have B₁ : 1 ≤ B := by linarith
  obtain ⟨t, ht⟩ := exists_gt (2 * b * (8 + 7 * (Module.finrank ℚ K - 1)))
  have t₀ : 0 < t := by omega
  obtain ⟨L, eL⟩ : ∃ L, L = 2 * t ^ 3 := ⟨_, rfl⟩
  have L₀ : 0 < L := by rw [eL]; positivity
  have value {N M : ℕ} (l : N ≤ M + 1) (m : Fin 3 → Fin N) (a : Fin 2 → Fin L) :
      ∃ w : 𝓞 K, σ w = d ^ (L * M) * exp (point x a * point y m) ∧ house (w : K) ≤ B ^ (L * M) := by
    obtain ⟨w, e, le⟩ := mono (L * M) (fun i => a i.1 * m i.2) fun i => by gcongr <;> omega
    refine ⟨w, ?_, by grw [le, BC]⟩
    simp only [e, point, sum_mul_sum, Complex.exp_sum, Fintype.prod_prod_type, ← Complex.exp_nat_mul, Nat.cast_mul, mul_mul_mul_comm]
  choose E eE hE using @value
  obtain ⟨ξ, ξ₀, zero, hξ⟩ := solve _ _ (E (t ^ 2).le_succ) _ (by simp; positivity) (by simp [eL]; ring) (one_le_pow₀ B₁) (hE _)
  let F (z : ℂ) := ∑ a, σ (ξ a) * exp (point x a * z)
  have eF {N M : ℕ} (l : N ≤ M + 1) (m) : σ (E l m ⬝ᵥ ξ : 𝓞 K) = d ^ (L * M) * F (point y m) := by
    simp only [dotProduct, map_sum, map_mul, F, Finset.mul_sum]
    exact sum_congr rfl fun a _ => by rw [eE]; ring
  suffices ∀ M ≥ t ^ 2, ∀ m : Fin 3 → Fin M, F (point y m) = 0 from
    ξ₀ (funext fun a => by simpa using eq_zero_of_boxes hy (injective_point hx) this a)
  refine Nat.le_induction (fun m => ?_) fun M big ih m => by_contra fun ne => ?_
  · simpa [show E _ m ⬝ᵥ ξ = 0 from congrFun zero m, d₀] using (eF (t ^ 2).le_succ m).symm
  have M₀ : 0 < M := lt_of_lt_of_le (by positivity) big
  obtain ⟨Q, eQ⟩ : ∃ Q, B ^ (L * M) = Q := ⟨_, rfl⟩
  have Q₀ : 0 < Q := by rw [← eQ]; positivity
  have card : (Fintype.card (Fin 2 → Fin L) : ℝ) ≤ Q ^ 2 := by
    grw [← eQ, ← B₂]; simp only [Fintype.card_fun, Fintype.card_fin]; norm_cast; gcongr
    exact (Nat.le_mul_of_pos_right _ M₀).trans Nat.lt_two_pow_self.le
  replace hξ (a) : house (ξ a : K) ≤ Q * Q ^ 2 * Q := (hξ a).trans <| by
    gcongr <;> rw [← eQ]
    · exact Bc.trans (le_self_pow₀ B₁ (by positivity))
    · gcongr
  have total : ∑ _a : Fin 2 → Fin L, Q * Q ^ 2 * Q * Q ≤ Q ^ 7 := by grw [sum_const, nsmul_eq_mul, card_univ, card]; exact le_of_eq (by ring)
  have size : house ((E le_rfl m ⬝ᵥ ξ : 𝓞 K) : K) ≤ Q ^ 7 := by
    rw [dotProduct_comm]; simp only [house, dotProduct, map_sum, map_mul]
    exact (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le (hξ a) (eQ ▸ hE le_rfl m a)).trans total
  have upper := schwarz (f := F) (C := Q ^ 7) (by positivity) (hY m le_rfl) (univ.map ⟨_, injective_point (N := M) hy⟩) (by fun_prop)
    (forall_mem_map.2 fun m _ => ⟨hY m M.le_succ, ih m⟩) fun z e => le_trans (norm_sum_le_of_le _ fun a _ =>
      norm_mul_le_of_le ((norm_embedding_le_house _ σ).trans (hξ a)) (by
        grw [norm_exp_le_exp_norm, norm_mul, hX a L.le_succ, e, ← eQ, ← Be, ← Real.exp_nat_mul]
        exact le_of_eq (by push_cast; ring_nf))) total
  have lower := liouville σ (w := E le_rfl m ⬝ᵥ ξ) fun z => by simpa [z, d₀, ne] using eF le_rfl m
  have := house_nonneg ((E le_rfl m ⬝ᵥ ξ : 𝓞 K) : K)
  grw [size, eF, norm_mul, norm_pow, Bd, eQ] at lower
  generalize Module.finrank ℚ K - 1 = g at lower ht
  simp only [card_map, card_univ, Fintype.card_fun, Fintype.card_fin] at upper
  have : (2 : ℝ) ^ M ^ 3 ≤ 2 ^ (2 * b * (8 + 7 * g) * (t ^ 3 * M)) := calc
    _ ≤ 2 ^ M ^ 3 * ‖F (point y m)‖ * (Q * (Q ^ 7) ^ g) := (le_mul_of_one_le_right (by positivity) lower).trans_eq (by ring)
    _ ≤ _ := by grw [upper, ← eQ, ← eB, eL]; exact le_of_eq (by simp only [← pow_mul, ← pow_add]; congr 1; ring)
  refine ((pow_le_pow_iff_right₀ one_lt_two).1 this).not_gt ?_
  calc _ < t * (t ^ 3 * M) := by gcongr
    _ = (t ^ 2) ^ 2 * M := by ring
    _ ≤ M ^ 2 * M := by gcongr

theorem independent_log {ι : Type} [Fintype ι] {p : ι → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime) :
    LinearIndependent ℕ fun a => (Real.log (p a) : ℂ) := Fintype.linearIndependent_iffₛ.2 fun f g e a => by
  classical
  have pos (a) : (0 : ℝ) < p a := mod_cast (prime a).pos
  replace e := congrArg (fun z : ℂ => Real.exp z.re) e
  simp only [re_sum, re_nsmul, ofReal_re, Real.exp_sum, Real.exp_nsmul, Real.exp_log (pos _)] at e
  have k (f : ι → ℕ) : (∏ a, p a ^ f a).factorization (p a) = f a := by
    rw [Nat.factorization_prod fun a _ => pow_ne_zero _ (prime a).ne_zero]
    simp [(prime _).factorization, Finsupp.single_apply, inj.eq_iff]
  rw [← k f, ← k g]; congr 2; exact_mod_cast e

theorem eq_zero_of_three_primes {p : Fin 3 → ℕ} (inj : p.Injective) (prime : ∀ a, (p a).Prime) {τ : ℝ}
    (h : ∀ a, IsAlgebraic ℚ (Circle.exp (τ * Real.log (p a)) : ℂ)) : τ = 0 := by_contra fun ne => by
  refine six_exponentials (x := ![1, τ * I]) (Fintype.linearIndependent_iffₛ.2 fun f g e => ?_) (independent_log inj prime)
    (Fin.forall_fin_two.2 ⟨fun a => ?_, fun a => ?_⟩)
  · simpa [Complex.ext_iff, ne] using e
  · simpa [exp_log, (prime a).ne_zero] using isAlgebraic_natCast (R := ℚ) (A := ℂ) (p a)
  · simpa [mul_right_comm] using h a

end GaussianFoundations.Motives.Classic
end

-- Ideles/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function

def near (F : Type) [NormedField F] [IsUltrametricDist F] {r : ℝ} (pos : 0 < r) : OpenSubgroup Fˣ where
  carrier := {y | ‖y.1‖ = 1 ∧ ‖y.1 - 1‖ < r}
  one_mem' := by simpa
  mul_mem' {x y} p q := ⟨by simp [p.1, q.1], by
    have := IsUltrametricDist.norm_add_le_max (x.1 * (y.1 - 1)) (x.1 - 1)
    rw [norm_mul, p.1, one_mul, mul_sub_one, sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt q.2 p.2)⟩
  inv_mem' {x} p := ⟨by simp [p.1], by
    rw [← one_mul ‖_‖, ← p.1, ← norm_mul, mul_sub_one, x.mul_inv, norm_sub_rev]; exact p.2⟩
  isOpen' := .and (by simpa [Metric.sphere] using (IsUltrametricDist.isOpen_sphere (0 : F) one_ne_zero).preimage Units.continuous_val)
    (isOpen_lt (by fun_prop) continuous_const)

variable (K : Type) [Field K] [NumberField K]

abbrev Idele := IdeleGroup (𝓞 K) K
abbrev Place := HeightOneSpectrum (𝓞 K)

variable {K}

abbrev diag : Kˣ →* Idele K := IdeleGroup.unitEmbedding (𝓞 K) K
abbrev atFin (v : Place K) : (v.adicCompletion K)ˣ →* Idele K := IdeleGroup.ofAdicCompletion (𝓞 K) K v
abbrev atInf (w : InfinitePlace K) : w.Completionˣ →* Idele K := IdeleGroup.ofCompletion (𝓞 K) K w

def fin (v : Place K) : Idele K →* (v.adicCompletion K)ˣ := Units.map ⟨⟨fun x => x.2 v, rfl⟩, fun _ _ => rfl⟩
def inf (w : InfinitePlace K) : Idele K →* w.Completionˣ := Units.map ⟨⟨fun x => x.1 w, rfl⟩, fun _ _ => rfl⟩

variable {v v' : Place K} {w w' : InfinitePlace K}

@[simp] theorem fin_atInf (u) : fin v (atInf w u) = 1 := Units.ext rfl
@[simp] theorem inf_atFin (u) : inf w (atFin v u) = 1 := Units.ext rfl

open Classical in
@[simp] theorem fin_self (u) : fin v (atFin v u) = u := Units.ext (by
  convert! Pi.mulSingle_eq_same (M := fun v : Place K => v.adicCompletion K) v u.1)

open Classical in
@[simp] theorem inf_self (u) : inf w (atInf w u) = u := Units.ext
  (@Pi.mulSingle_eq_same _ InfinitePlace.Completion _ (Classical.decEq _) w u.1)

theorem fin_ne (h : v' ≠ v) (u) : fin v' (atFin v u) = 1 := Units.ext
  (@Pi.mulSingle_eq_of_ne _ (fun v : Place K => v.adicCompletion K) _ (Classical.decEq _) _ _ h u.1)

theorem inf_ne (h : w' ≠ w) (u) : inf w' (atInf w u) = 1 := Units.ext
  (@Pi.mulSingle_eq_of_ne _ InfinitePlace.Completion _ (Classical.decEq _) _ _ h u.1)

theorem fin_diag (a : Kˣ) : (fin v (diag a)).1 = algebraMap K _ a := rfl
theorem inf_diag (a : Kˣ) : (inf w (diag a)).1 = algebraMap K _ a := rfl

theorem continuous_fin (v : Place K) : Continuous (fin v) :=
  Continuous.units_map _ ((RestrictedProduct.continuous_eval v).comp continuous_snd)

theorem continuous_inf (w : InfinitePlace K) : Continuous (inf w) := Continuous.units_map _ ((continuous_apply w).comp continuous_fst)

theorem continuous_atInf (w : InfinitePlace K) : Continuous (atInf w) :=
  letI := Classical.decEq (InfinitePlace K)
  Continuous.units_map _ ((continuous_mulSingle w).prodMk continuous_const)

theorem fin_val (x : Idele K) : (fin v x).1 = x.1.2 v := rfl

theorem mem_integers {y : v.adicCompletion K} : y ∈ v.adicCompletionIntegers K ↔ ‖y‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem eventually_unit (x : Idele K) : ∀ᶠ v in cofinite, ‖(fin v x).1‖ = 1 := by
  have : IsUnit x.1.2 := .of_mul_eq_one x.2.2 (congrArg Prod.snd x.val_inv)
  filter_upwards [(FiniteAdeleRing.isUnit_iff.1 this).2] with v h
  rwa [fin_val, Valued.toNormedField.norm_eq_one_iff]

theorem units_nhds : ∀ᶠ x : Idele K in 𝓝 1, ∀ v, ‖(fin v x).1‖ = 1 := by
  have h : ∀ᶠ x : Idele K in 𝓝 1, ∀ v : Place K, (fin v x).1 ∈ v.adicCompletionIntegers K :=
    ((RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _).preimage
      (continuous_snd.comp (Units.continuous_val (M := AdeleRing (𝓞 K) K)))).mem_nhds fun v => one_mem (v.adicCompletionIntegers K)
  filter_upwards [h, (continuous_inv.tendsto' 1 1 inv_one).eventually h] with x a b v
  have b := mem_integers.1 (b v)
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at b
  exact le_antisymm (mem_integers.1 (a v)) b

theorem tendsto_one {ι : Type} {l : Filter ι} {x : ι → Idele K} (a : ∀ i w, inf w (x i) = 1) (b : ∀ i v, ‖(fin v (x i)).1‖ = 1)
    (c : ∀ v, Tendsto (fun i => (fin v (x i)).1) l (𝓝 1)) : Tendsto x l (𝓝 1) := by
  have key (x : ι → Idele K) (a : ∀ i w, inf w (x i) = 1) (b : ∀ i v, ‖(fin v (x i)).1‖ = 1)
      (c : ∀ v, Tendsto (fun i => (fin v (x i)).1) l (𝓝 1)) : Tendsto (fun i => (x i).1) l (𝓝 1) := by
    let y (i) (v : Place K) : v.adicCompletionIntegers K := ⟨fin v (x i), mem_integers.2 (b i v).le⟩
    have t : Tendsto y l (𝓝 1) := tendsto_pi_nhds.2 fun v => tendsto_subtype_rng.2 (c v)
    have t := ((RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)
      (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))).continuous.tendsto _).comp t
    have s : Tendsto (fun i => (x i).1.1) l (𝓝 1) := tendsto_const_nhds.congr fun i => funext fun w => congrArg Units.val (a i w).symm
    exact s.prodMk_nhds t
  exact Units.isInducing_embedProduct.tendsto_nhds_iff.2 ((key x a b c).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp
    (key (fun i => (x i)⁻¹) (by simp [a]) (by simp [b]) fun v => by simpa using (c v).inv₀ one_ne_zero)))

theorem exists_near (T : Finset (Place K)) (x : Idele K) {ε : ℝ} (h : 0 < ε) :
    ∃ a : K, (∀ w, dist (inf w x).1 (algebraMap K _ a) < ε) ∧ ∀ v ∈ T, dist (fin v x).1 (algebraMap K _ a) < ε := by
  choose b hb using fun w => (InfinitePlace.Completion.denseRange_coe w).exists_dist_lt (inf w x).1 (half_pos h)
  choose c hc using fun v : Place K => (v.denseRange_algebraMap K).exists_dist_lt (fin v x).1 (half_pos h)
  let f : InfinitePlace K ⊕ T → AbsoluteValue K ℝ := Sum.elim (·.1) fun v => HeightOneSpectrum.adicAbv K v.1
  have lt (v : Place K) (a : 𝓞 K) : HeightOneSpectrum.adicAbv K v a < 1 ↔ a ∈ v.asIdeal := v.adicAbv_coe_lt_one_iff ..
  have ne (w : InfinitePlace K) (v : Place K) : ¬w.1.IsEquiv (HeightOneSpectrum.adicAbv K v) := fun e => by
    have : w (2 : ℕ) ≤ 1 := e.le_one_iff.2 (HeightOneSpectrum.adicAbv_natCast_le_one K v 2)
    norm_num [← w.norm_embedding_eq, map_ofNat] at this
  have dense := AbsoluteValue.denseRange_algebraMap_pi (v := f) (by
    rintro (w | v)
    · exact w.isNontrivial
    · obtain ⟨a, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.1.ne_bot
      exact ⟨a, by simpa, ((lt v a).2 m).ne⟩) (by
    rintro (w | v) (w' | v') n e
    · exact n (congrArg _ (InfinitePlace.eq_iff_isEquiv.2 e))
    · exact ne _ _ e
    · exact ne _ _ e.symm
    · exact n (congrArg _ (by ext a; rw [← lt, ← lt]; exact e.lt_one_iff)))
  obtain ⟨a, ha⟩ := dense.exists_dist_lt (Sum.rec b fun v => WithAbs.toAbs _ (c v)) (half_pos h)
  replace ha := (dist_pi_lt_iff (half_pos h)).1 ha
  refine ⟨a, fun w => (dist_triangle _ _ _).trans_lt ((add_lt_add (hb w) ?_).trans_eq (add_halves ε)),
    fun v m => (dist_triangle _ _ _).trans_lt ((add_lt_add (hc v) ?_).trans_eq (add_halves ε))⟩
  · exact (UniformSpace.Completion.dist_eq (b w) (WithAbs.toAbs _ a)).trans_lt (ha (.inl w))
  · rw [dist_eq_norm, ← map_sub]
    exact (FinitePlace.norm_embedding v _).trans_lt ((dist_eq_norm ..).symm.trans_lt (ha (.inr ⟨v, m⟩)))

variable (χ : Idele K →ₜ* Circle)

theorem exists_level : ∃ (S : Finset (Place K)) (r : ℝ), 0 < r ∧ ∀ x, (∀ w, inf w x = 1) → (∀ v, ‖(fin v x).1‖ = 1) →
    (∀ v ∈ S, ‖(fin v x).1 - 1‖ < r) → χ x = 1 := by
  classical
  by_contra! n
  have (i : Finset (Place K) × ℕ) : ∃ x, (∀ w, inf w x = 1) ∧ (∀ v, ‖(fin v x).1‖ = 1) ∧
      (∀ v ∈ i.1, ‖(fin v x).1 - 1‖ < 1 / (i.2 + 1)) ∧ χ x ∉ Circle.centeredArc (Real.pi / 2) := by
    have pos : (0 : ℝ) < 1 / (i.2 + 1) := by positivity
    obtain ⟨x, a, b, c, d⟩ := n i.1 _ pos
    by_contra! n
    exact d (Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ => map_pow χ x k ▸
      n (x ^ k) (by simp [a]) (by simp [b]) fun v m => by rw [map_pow]; exact ((near _ pos).pow_mem (x := fin v x) ⟨b v, c v m⟩ k).2)
  choose x a b c d using this
  have t : Tendsto x (atTop ×ˢ atTop) (𝓝 1) := tendsto_one a b fun v => tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (((eventually_ge_atTop {v}).prod_inl _).mono fun i h => (c i v (h (Finset.mem_singleton_self v))).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
  obtain ⟨i, h⟩ := (((χ.continuous.tendsto' 1 1 (map_one χ)).comp t).eventually_mem
    (Circle.hasBasis_centeredArc_div_two_pow.mem_of_mem (i := 0) trivial)).exists
  exact d i (by simpa using h)

theorem exists_radius (v : Place K) : ∃ r > 0, ∀ u : (v.adicCompletion K)ˣ, ‖u.1 - 1‖ < r → χ (atFin v u) = 1 ∧ ‖u.1‖ = 1 := by
  obtain ⟨S, r, pos, h⟩ := exists_level χ
  refine ⟨min r 1, by positivity, fun u lt => ?_⟩
  rw [lt_min_iff] at lt
  have one : ‖u.1‖ = 1 := by
    simpa [lt.2.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u.1 - 1) (y := 1) (by simpa using lt.2.ne)
  refine ⟨h _ (by simp) (fun v' => ?_) fun v' _ => ?_, one⟩ <;> rcases eq_or_ne v' v with rfl | n <;> simp [fin_ne, *]

theorem continuous_component (v : Place K) : Continuous fun u => χ (atFin v u) := by
  obtain ⟨r, pos, h⟩ := exists_radius χ v
  exact continuous_of_continuousAt_one (χ.toMonoidHom.comp (atFin v))
    (EventuallyEq.continuousAt (y := 1) (mem_of_superset (near _ pos).mem_nhds_one fun u m => (h u m.2).1))

theorem eq_prod (x : Idele K) : χ x = (∏ w, χ (atInf w (inf w x))) * ∏ᶠ v, χ (atFin v (fin v x)) := by
  classical
  obtain ⟨S, r, pos, h⟩ := exists_level χ
  obtain ⟨T, sub, unit⟩ : ∃ T, S ⊆ T ∧ ∀ v ∉ T, ‖(fin v x).1‖ = 1 :=
    ⟨S ∪ (eventually_cofinite.1 (eventually_unit x)).toFinset, Finset.subset_union_left, by simp +contextual⟩
  rw [finprod_eq_prod_of_mulSupport_subset (s := T), ← map_prod, ← map_prod, ← map_mul, ← div_eq_one, ← map_div]
  · have e (v) : fin v (∏ v ∈ T, atFin v (fin v x)) = if v ∈ T then fin v x else 1 := by
      rw [map_prod, ← Finset.prod_ite_eq T v fun _ => fin v x]
      refine Finset.prod_congr rfl fun v' _ => ?_
      rcases eq_or_ne v v' with rfl | n <;> simp [fin_ne, *]
    refine h _ (fun w => ?_) (fun v => ?_) fun v m => ?_ <;> rw [map_div, map_mul]
    · rw [map_prod, Finset.prod_eq_single w fun _ _ n => inf_ne n.symm _] <;> simp
    · rw [e]; split <;> simp [*]
    · rw [e]; simpa [sub m]
  · refine mulSupport_subset_iff'.2 fun v n => h _ (by simp) (fun v' => ?_) fun v' m => ?_
    · rcases eq_or_ne v' v with rfl | k
      exacts [by simp [unit _ n], by simp [fin_ne k]]
    · simpa [fin_ne (ne_of_mem_of_not_mem (sub m) n)]

theorem eq_one (triv : ∀ a, χ (diag a) = 1) (T : Finset (Place K)) (h : ∀ v ∉ T, ∀ u, χ (atFin v u) = 1) (x) : χ x = 1 := by
  have e (x) : χ x = (∏ w, χ (atInf w (inf w x))) * ∏ v ∈ T, χ (atFin v (fin v x)) := by
    rw [eq_prod χ x, finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset_iff'.2 fun v n => h v n _)]
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  have (n : ℕ) : ∃ a, (∀ w, dist (inf w x).1 (inf w (diag a)).1 < 1 / (n + 1)) ∧
      ∀ v ∈ T, dist (fin v x).1 (fin v (diag a)).1 < 1 / (n + 1) := by
    obtain ⟨a, p, q⟩ := exists_near T x (lt_min (n.one_div_pos_of_nat (α := ℝ)) (inf w₀ x).norm_pos)
    simp only [lt_min_iff] at p q
    exact ⟨.mk0 a fun z => (p w₀).2.ne (by rw [z, map_zero, dist_zero_right]), fun w => (p w).1, fun v m => (q v m).1⟩
  choose a p q using this
  have lim {F : Type} [NormedField F] {u : ℕ → Fˣ} {y : Fˣ} (h : ∀ n, dist y.1 (u n).1 < 1 / (n + 1)) : Tendsto u atTop (𝓝 y) :=
    Units.isEmbedding_val₀.tendsto_nhds_iff.2 (tendsto_const_nhds.congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat))
  have : Tendsto (fun n => χ (diag (a n))) atTop (𝓝 (χ x)) := by
    rw [funext fun n => e (diag (a n)), e x]
    exact (tendsto_finsetProd _ fun w _ => ((χ.continuous.comp (continuous_atInf w)).tendsto _).comp (lim (p · w))).mul
      (tendsto_finsetProd _ fun v m => ((continuous_component χ v).tendsto _).comp (lim (q · v m)))
  simpa [triv, eq_comm] using this

end GaussianFoundations.Ideles
end
end

-- Ideles/ArchimedeanComponents.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding InfinitePlace.Completion
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

abbrev Adele := AdeleRing (𝓞 K) K

variable {K}

def ev (v : Place K) : Adele K →+* v.adicCompletion K where
  toFun z := z.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def arch : Adele K →+* mixedSpace K := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toRingHom.comp (RingHom.fst _ _)

def withArch (y : mixedSpace K) (z : Adele K) : Adele K := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm y, z.2)

@[simp] theorem arch_withArch (y) (z : Adele K) : arch (withArch y z) = y := (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply y
@[simp] theorem ev_withArch (v y) (z : Adele K) : ev v (withArch y z) = ev v z := rfl
@[simp] theorem arch_algebraMap (a : K) : arch (algebraMap K _ a) = mixedEmbedding K a :=
  (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm
@[simp] theorem ev_algebraMap (v : Place K) (a : K) : ev v (algebraMap K _ a) = algebraMap K _ a := rfl
theorem fin_eq_ev (v : Place K) (x : Idele K) : (fin v x).1 = ev v x.1 := rfl

theorem Adele.ext {z z' : Adele K} (a : arch z = arch z') (f : ∀ v, ev v z = ev v z') : z = z' :=
  Prod.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace K).injective a) (FiniteAdeleRing.ext K f)

theorem eventually_norm_le (z : Adele K) : ∀ᶠ v in cofinite, ‖ev v z‖ ≤ 1 := z.2.2.mono fun _ => mem_integers.1

theorem normAtPlace_arch (w : InfinitePlace K) (z : Adele K) : normAtPlace w (arch z) = ‖z.1 w‖ := by
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h]
    exact (isometry_extensionEmbeddingOfIsReal h).norm_map_of_map_zero (map_zero _) _
  · rw [normAtPlace_apply_of_isComplex h]
    exact (isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) _

theorem norm_le_iff_normAtPlace {y : mixedSpace K} {r : ℝ} : ‖y‖ ≤ r ↔ ∀ w, normAtPlace w y ≤ r := by
  simp [norm_eq_sup'_normAtPlace]

theorem normAtPlace_le (w) (y : mixedSpace K) : normAtPlace w y ≤ ‖y‖ := norm_le_iff_normAtPlace.1 le_rfl w

theorem arch_eq_one_iff {x : Idele K} : arch x.1 = 1 ↔ ∀ w, inf w x = 1 :=
  (map_eq_one_iff _ (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective).trans
    ⟨fun h w => Units.ext (congrFun h w), fun h => funext fun w => congrArg Units.val (h w)⟩

theorem continuous_ev (v : Place K) : Continuous (ev v) := (RestrictedProduct.continuous_eval v).comp continuous_snd

theorem continuous_arch : Continuous (arch (K := K)) :=
  .prodMk (continuous_pi fun w => (isometry_extensionEmbeddingOfIsReal w.2).continuous.comp ((continuous_apply w.1).comp continuous_fst))
    (continuous_pi fun w => (isometry_extensionEmbedding w.1).continuous.comp ((continuous_apply w.1).comp continuous_fst))

theorem continuous_mixed_symm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
  refine continuous_pi fun w => AddMonoidHomClass.continuous_of_bound
    ((Pi.evalRingHom _ w).comp (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toRingHom : mixedSpace K →+* w.Completion) 1 fun y => ?_
  refine (normAtPlace_arch w (withArch y 0)).symm.trans_le ?_
  simpa using normAtPlace_le w y

theorem continuous_withArch {X : Type} [TopologicalSpace X] {f : X → mixedSpace K} {g : X → Adele K} (a : Continuous f)
    (b : Continuous g) : Continuous fun x => withArch (f x) (g x) :=
  (continuous_mixed_symm.comp a).prodMk (continuous_snd.comp b)

def archIdele : (mixedSpace K)ˣ →* Idele K :=
  Units.map ⟨⟨(withArch · 1), by apply Adele.ext <;> simp⟩, fun _ _ => by apply Adele.ext <;> simp⟩

theorem archIdele_val (y : (mixedSpace K)ˣ) : (archIdele y).1 = withArch y.1 1 := rfl
@[simp] theorem arch_archIdele (y : (mixedSpace K)ˣ) : arch (archIdele y).1 = y := arch_withArch ..
@[simp] theorem ev_archIdele (v) (y : (mixedSpace K)ˣ) : ev v (archIdele y).1 = 1 := rfl
@[simp] theorem fin_archIdele (v) (y : (mixedSpace K)ˣ) : fin v (archIdele y) = 1 := Units.ext rfl

theorem extensionEmbedding_of_arch {z : Adele K} {r : ℝ} (h : arch z = algebraMap ℝ _ r) (w : InfinitePlace K) :
    extensionEmbedding w (z.1 w) = r := by
  rcases w.isReal_or_isComplex with k | k
  · rw [← extensionEmbeddingOfIsReal_apply k]
    exact congrArg (fun y : mixedSpace K => (y.1 ⟨w, k⟩ : ℂ)) h
  · exact congrArg (fun y : mixedSpace K => y.2 ⟨w, k⟩) h

instance : T2Space (Adele K) :=
  .of_injective_continuous (f := fun z => (arch z, fun v => ev v z))
    (fun _ _ h => Adele.ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))) (by exact continuous_arch.prodMk (continuous_pi continuous_ev))

end GaussianFoundations.Ideles
end
end

-- Ideles/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding MeasureTheory Module

variable (K : Type) [Field K] [NumberField K]

abbrev Class := IdeleClassGroup (𝓞 K) K

instance : CommGroup (Class K) := QuotientGroup.Quotient.commGroup _

variable {K}

def inorm : Idele K →* ℝ where
  toFun x := (∏ w, ‖(inf w x).1‖ ^ w.mult) * ∏ᶠ v, ‖(fin v x).1‖
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Units.val_mul, norm_mul, mul_pow, Finset.prod_mul_distrib]
    rw [finprod_mul_distrib (eventually_unit x) (eventually_unit y)]; ring

theorem inorm_apply (x : Idele K) : inorm x = (∏ w, ‖(inf w x).1‖ ^ w.mult) * ∏ᶠ v, ‖(fin v x).1‖ := rfl

theorem inorm_eq (x : Idele K) : inorm x = mixedEmbedding.norm (arch x.1) * ∏ᶠ v, ‖ev v x.1‖ := by
  simp only [mixedEmbedding.norm_apply, normAtPlace_arch]; rfl

theorem inorm_pos (x : Idele K) : 0 < inorm x :=
  lt_of_le_of_ne' (mul_nonneg (by positivity) (finprod_nonneg fun _ => norm_nonneg _)) ((Group.isUnit x).map inorm).ne_zero

@[simp] theorem inorm_diag (a : Kˣ) : inorm (diag a) = 1 := by
  have h := NumberField.FiniteAdeleRing.unitEmbedding_norm_eq_inv_abs_norm a
  rw [NumberField.FiniteAdeleRing.norm_eq_finprod_of_unit] at h
  have : ∏ᶠ v, ‖ev v (diag a).1‖ = ((|Algebra.norm ℚ (a : K)|⁻¹ : ℚ) : ℝ) := h
  rw [inorm_eq, this, show (diag a).1 = algebraMap K _ a from rfl, arch_algebraMap, norm_eq_norm]
  simp

def pos (c : Class K) : ℝ :=
  -Real.log (QuotientGroup.lift (IdeleGroup.principalSubgroup (𝓞 K) K) inorm (by rintro _ ⟨a, rfl⟩; exact inorm_diag a) c)

theorem pos_mk (x : Idele K) : pos (x : Class K) = -Real.log (inorm x) := rfl

theorem inorm_eq_exp (x : Idele K) : inorm x = Real.exp (-pos (x : Class K)) := by
  rw [pos_mk, neg_neg, Real.exp_log (inorm_pos x)]

@[simp] theorem pos_mul (c c' : Class K) : pos (c * c') = pos c + pos c' := by
  induction c using QuotientGroup.induction_on with | H x
  induction c' using QuotientGroup.induction_on with | H y
  rw [← QuotientGroup.mk_mul, pos_mk, map_mul, Real.log_mul (inorm_pos x).ne' (inorm_pos y).ne', neg_add]; rfl

@[simp] theorem pos_one : pos (1 : Class K) = 0 := by simp [pos]
@[simp] theorem pos_inv (c : Class K) : pos c⁻¹ = -pos c := by simp [pos]
@[simp] theorem pos_div (c c' : Class K) : pos (c / c') = pos c - pos c' := by simp [div_eq_mul_inv, sub_eq_add_neg]
@[simp] theorem pos_pow (c : Class K) (n : ℕ) : pos (c ^ n) = n * pos c := by simp [pos]
@[simp] theorem pos_zpow (c : Class K) (n : ℤ) : pos (c ^ n) = n * pos c := by simp [pos]

theorem continuous_inorm : Continuous (inorm (K := K)) := by
  refine continuous_of_continuousAt_one inorm (ContinuousAt.congr
    ((mixedEmbedding.continuous_norm K).comp (continuous_arch.comp Units.continuous_val)).continuousAt (units_nhds.mono fun x h => ?_))
  simp [inorm_eq, ← fin_eq_ev, h]

theorem continuous_pos : Continuous (pos (K := K)) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_inorm.log fun x => (inorm_pos x).ne').neg

variable (K) in
def realIdele (t : ℝ) : Idele K :=
  archIdele (Units.map (algebraMap ℝ (mixedSpace K)).toMonoidHom (.mk0 _ (Real.exp_ne_zero (-t / finrank ℚ K))))

@[simp] theorem arch_realIdele (t : ℝ) : arch (realIdele K t).1 = algebraMap ℝ _ (Real.exp (-t / finrank ℚ K)) := arch_archIdele _
@[simp] theorem ev_realIdele (v) (t : ℝ) : ev v (realIdele K t).1 = 1 := rfl
@[simp] theorem fin_realIdele (v) (t : ℝ) : fin v (realIdele K t) = 1 := fin_archIdele ..

theorem inf_realIdele (w : InfinitePlace K) (t : ℝ) :
    InfinitePlace.Completion.extensionEmbedding w (inf w (realIdele K t)).1 = Real.exp (-t / finrank ℚ K) :=
  extensionEmbedding_of_arch (arch_realIdele t) w

theorem realIdele_add (s t : ℝ) : realIdele K (s + t) = realIdele K s * realIdele K t :=
  Units.ext (Adele.ext (by simp only [Units.val_mul, map_mul, arch_realIdele, neg_add, add_div, Real.exp_add]) (by simp))

@[simp] theorem realIdele_zero : realIdele K 0 = 1 := by simpa using realIdele_add (K := K) 0 0

theorem realIdele_neg (t : ℝ) : realIdele K (-t) = (realIdele K t)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← realIdele_add])

@[simp] theorem inorm_realIdele (t : ℝ) : inorm (realIdele K t) = Real.exp (-t) := by
  have : (finrank ℚ K : ℝ) ≠ 0 := mod_cast finrank_pos.ne'
  rw [inorm_eq, arch_realIdele, Algebra.algebraMap_eq_smul_one, mixedEmbedding.norm_smul]
  simp [← Real.exp_nat_mul, mul_div_cancel₀ _ this]

theorem continuous_realIdele : Continuous (realIdele K) := by
  have : Continuous fun t => (realIdele K t).1 :=
    continuous_withArch (f := fun t : ℝ => algebraMap ℝ _ (Real.exp (-t / finrank ℚ K))) (by fun_prop) continuous_const
  exact Units.continuous_iff.2 ⟨this, by simpa [comp_def, realIdele_neg] using this.comp continuous_neg⟩

variable (K) in
def real (t : ℝ) : Class K := realIdele K t

theorem real_add (s t : ℝ) : real K (s + t) = real K s * real K t := by simp [real, realIdele_add]
@[simp] theorem real_zero : real K 0 = 1 := by simp [real]
theorem real_neg (t : ℝ) : real K (-t) = (real K t)⁻¹ := by simp [real, realIdele_neg]
@[simp] theorem pos_real (t : ℝ) : pos (real K t) = t := by simp [real, pos_mk]
theorem continuous_real : Continuous (real K) := QuotientGroup.continuous_mk.comp continuous_realIdele

abbrev pnorm (v : Place K) : ℕ := v.asIdeal.absNorm

theorem one_lt_pnorm (v : Place K) : 1 < pnorm v := HeightOneSpectrum.one_lt_absNorm v

variable (K) in
abbrev DegOne := {v : Place K // (pnorm v).Prime}

def uniformiser (v : Place K) : 𝓞 K := v.intValuation_exists_uniformizer.choose

theorem intValuation_uniformiser (v : Place K) : v.intValuation (uniformiser v) = WithZero.exp (-1) :=
  v.intValuation_exists_uniformizer.choose_spec

theorem norm_uniformiser (v : Place K) : ‖algebraMap K (v.adicCompletion K) (uniformiser v)‖ = (pnorm v : ℝ)⁻¹ := by
  refine (FinitePlace.norm_embedding_int K v (uniformiser v)).trans ?_
  rw [intValuation_uniformiser, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change (((pnorm v : NNReal) ^ (-1 : ℤ) : NNReal) : ℝ) = _
  simp

def primeIdele (v : Place K) : Idele K := atFin v (.mk0 (algebraMap K _ (uniformiser v)) fun h => by
  have := norm_uniformiser v
  rw [h, norm_zero, eq_comm, inv_eq_zero, Nat.cast_eq_zero] at this
  exact absurd this (one_lt_pnorm v).ne_bot)

@[simp] theorem inf_primeIdele (w) (v : Place K) : inf w (primeIdele v) = 1 := inf_atFin _
@[simp] theorem arch_primeIdele (v : Place K) : arch (primeIdele v).1 = 1 := arch_eq_one_iff.2 (by simp)

theorem ev_primeIdele (v : Place K) : ev v (primeIdele v).1 = algebraMap K _ (uniformiser v) := by
  rw [← fin_eq_ev, primeIdele, fin_self]; rfl

@[simp] theorem norm_ev_primeIdele (v : Place K) : ‖ev v (primeIdele v).1‖ = (pnorm v : ℝ)⁻¹ := by rw [ev_primeIdele, norm_uniformiser]

theorem ev_primeIdele_ne {v v' : Place K} (h : v' ≠ v) : ev v' (primeIdele v).1 = 1 := by rw [← fin_eq_ev, primeIdele, fin_ne h]; rfl

@[simp] theorem inorm_primeIdele (v : Place K) : inorm (primeIdele v) = (pnorm v : ℝ)⁻¹ := by
  rw [inorm_eq, finprod_eq_single _ v fun v' h => by simp [ev_primeIdele_ne h]]
  simp

def primeClass (v : Place K) : Class K := primeIdele v

@[simp] theorem pos_primeClass (v : Place K) : pos (primeClass v) = Real.log (pnorm v) := by simp [primeClass, pos_mk]

variable (K) in
def level (N : ℕ) : Subgroup (Idele K) where
  carrier := {x | (∀ w, inf w x = 1) ∧ ∀ v, ‖(fin v x).1‖ = 1 ∧ ‖(fin v x).1 - 1‖ ≤ ‖(N : v.adicCompletion K)‖}
  one_mem' := by simp
  mul_mem' {x y} p q := ⟨by simp [p.1, q.1], fun v => ⟨by simp [(p.2 v).1, (q.2 v).1], by
    have := IsUltrametricDist.norm_add_le_max ((fin v x).1 * ((fin v y).1 - 1)) ((fin v x).1 - 1)
    rw [norm_mul, (p.2 v).1, one_mul, mul_sub_one, sub_add_sub_cancel] at this
    exact this.trans (max_le (q.2 v).2 (p.2 v).2)⟩⟩
  inv_mem' {x} p := ⟨by simp [p.1], fun v => ⟨by simp [(p.2 v).1], by
    rw [map_inv, ← one_mul ‖_‖, ← (p.2 v).1, ← norm_mul, mul_sub_one, Units.mul_inv, norm_sub_rev]; exact (p.2 v).2⟩⟩

theorem mem_level {N : ℕ} {x : Idele K} :
    x ∈ level K N ↔ arch x.1 = 1 ∧ ∀ v, ‖ev v x.1‖ = 1 ∧ ‖ev v x.1 - 1‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  rw [arch_eq_one_iff]; rfl

variable (K)

def U (N : ℕ) : Subgroup (Class K) := (level K N).map (QuotientGroup.mk' _)

instance (priority := high) : MeasurableSpace (Class K) := borel _
instance : BorelSpace (Class K) := ⟨rfl⟩

instance : MeasureSpace (Class K) := ⟨Classical.epsilon fun μ => μ.IsHaarMeasure ∧ MeasurePreserving pos μ⟩

structure Onto (Z : Flow) where
  map : Class K →ₜ* Z
  surjective : Surjective map
  pos_map : ∀ c, Z.pos (map c) = pos c
  map_real : ∀ t, map (real K t) = Z.real t

@[simp] alias fgx534_1 := Onto.pos_map
@[simp] alias fgx534_2 := Onto.map_real

class Facts : Prop where
  t2 : T2Space (Class K)
  locallyCompact : LocallyCompactSpace (Class K)
  secondCountable : SecondCountableTopology (Class K)
  haar : (volume : Measure (Class K)).IsHaarMeasure
  isCompact_preimage_pos {s : Set ℝ} : IsCompact s → IsCompact (pos ⁻¹' s : Set (Class K))
  measurePreserving_pos : MeasurePreserving (pos (K := K))
  measurePreserving {Z : Flow} (f : Onto K Z) : MeasurePreserving f.map
  exists_U_subset {V : Set (Class K)} : V ∈ 𝓝 1 → ∃ N ≠ 0, (U K N : Set (Class K)) ⊆ V
  exists_U_le_ker (χ : Class K →ₜ* Circle) : ∃ N ≠ 0, ∀ u ∈ U K N, χ u = 1

instance fgx534_3 : FoundationFieldType (@Facts.t2) := @Facts.t2
instance fgx534_4 : FoundationFieldType (@Facts.locallyCompact) := @Facts.locallyCompact
instance fgx534_5 : FoundationFieldType (@Facts.secondCountable) := @Facts.secondCountable
instance fgx534_6 : FoundationFieldType (@Facts.haar) := @Facts.haar

end GaussianFoundations.Ideles
end
end

-- Hecke/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Ideles Filter Topology MeasureTheory

variable (K : Type) [Field K] [NumberField K]

def HeckeEquidistribution : Prop := ∀ f : Ideles.Class K → ℝ, Continuous f → HasCompactSupport f →
  Tendsto (fun z => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (primeClass v.1 * z⁻¹)) (comap pos atTop) (𝓝 (∫ u, f u))

def WeilBound : Prop := ∀ (χ : Ideles.Class K →ₜ* Circle) (ε : ℝ), 0 < ε → ∃ f : Ideles.Class K → ℝ,
  Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ (∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < ε ∧ |pos u| < ε) ∧
    ∃ C y : ℝ, ∀ z, y ≤ pos z → ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹) ≤
      Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2)

variable {K} in
def primeMass (S : Set (DegOne K)) : ℝ := ∑ᶠ v ∈ S, Real.log (pnorm v.1) / pnorm v.1

class PrimeFacts : Prop where
  equidistribution : HeckeEquidistribution K
  tendsto_flow {Z : Flow} (q : Onto K Z) (f : Z → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun z => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (q.map (primeClass v.1) * z⁻¹))
      (comap Z.pos atTop) (𝓝 (∫ u, f u))
  tendsto_set {Z : Flow} (q : Onto K Z) (O : Set Z) : Bornology.IsBounded O → volume (frontier O) = 0 →
    Tendsto (fun z => primeMass {v : DegOne K | q.map (primeClass v.1) * z⁻¹ ∈ O}) (comap Z.pos atTop) (𝓝 (volume.real O))
  mertens (ε : ℝ) : 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ b, a ≤ b →
    |primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Set.Ioc a b} - (b - a)| ≤ ε * (b - a + 1)
  chebyshev : ∃ C > 0, ∀ a b : ℝ, a ≤ b → primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Set.Icc a b} ≤ C * (b - a + 1)
  exists_prime (c : ℝ) : 1 < c → ∀ᶠ x : ℝ in atTop, ∃ v : DegOne K, x < pnorm v.1 ∧ pnorm v.1 ≤ c * x

theorem finite_pnorm_le (x : ℝ) : {v : DegOne K | pnorm v.1 ≤ x}.Finite :=
  ((Ideal.finite_setOfPred_absNorm_le ⌊x⌋₊).preimage
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective).injOn).subset fun _ h => Nat.le_floor h

theorem finite_log_le (y : ℝ) : {v : DegOne K | Real.log (pnorm v.1) ≤ y}.Finite :=
  (finite_pnorm_le K y.exp).subset fun _ => Real.le_exp_of_log_le

variable {K} in
theorem finite_support {M : Type*} [Zero M] {f : Ideles.Class K → M} (h : HasCompactSupport f) (z : Ideles.Class K) :
    {v : DegOne K | f (primeClass v.1 * z⁻¹) ≠ 0}.Finite := by
  obtain ⟨y, b⟩ := h.bddAbove_image continuous_pos.continuousOn
  exact (finite_log_le K (y + pos z)).subset fun v n => by simpa using b ⟨_, subset_tsupport _ n, rfl⟩

end GaussianFoundations
end
end

-- Hecke/LFunctions/RapidDecay.lean
section
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Real

variable {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] {f g : E → ℂ}

structure Fast (f : E → ℂ) : Prop where
  continuous : Continuous f
  bound (A : ℝ) : ∃ C, ∀ x, ‖f x‖ ≤ C * exp (-A * ‖x‖)

namespace Fast

theorem of_large (c : Continuous f) (A₀ : ℝ) (h : ∀ A ≥ A₀, ∃ C, ∀ x, ‖f x‖ ≤ C * exp (-A * ‖x‖)) : Fast f :=
  ⟨c, fun A => by
    obtain ⟨C, k⟩ := h (max A A₀) (le_max_right ..)
    exact ⟨|C|, fun x => (k x).trans (by gcongr; exacts [le_abs_self _, le_max_left ..])⟩⟩

theorem bound' (h : Fast f) (A : ℝ) : ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C * exp (-A * ‖x‖) := by
  obtain ⟨C, k⟩ := h.bound A
  exact ⟨|C|, abs_nonneg _, fun x => (k x).trans (by gcongr; exact le_abs_self _)⟩

theorem mul (h : Fast f) (c : Continuous g) {B D : ℝ} (b : ∀ x, ‖g x‖ ≤ B * exp (D * ‖x‖)) :
    Fast fun x => g x * f x :=
  ⟨c.mul h.1, fun A => by
    obtain ⟨C, k⟩ := h.bound (A + D)
    refine ⟨B * C, fun x => (norm_mul_le_of_le (b x) (k x)).trans_eq ?_⟩
    rw [mul_mul_mul_comm, ← exp_add]; ring_nf⟩

theorem const_mul (h : Fast f) (c : ℂ) : Fast fun x => c * f x := h.mul continuous_const (B := ‖c‖) (D := 0) (by simp)

theorem comp (h : Fast f) {e : E' → E} (c : Continuous e) {a b : ℝ} (le : ∀ x, ‖x‖ ≤ a * ‖e x‖ + b) :
    Fast fun x => f (e x) :=
  of_large (h.1.comp c) 0 fun A hA => by
    obtain ⟨C, hC, k⟩ := h.bound' (A * a)
    refine ⟨C * exp (A * b), fun x => (k _).trans ?_⟩
    rw [mul_assoc C, ← exp_add]; gcongr C * exp ?_
    nlinarith [le x]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exp_mul (h : Fast f) (ℓ : E →ₗ[ℝ] ℂ) : Fast fun x => Complex.exp (ℓ x) * f x :=
  h.mul ℓ.continuous_of_finiteDimensional.cexp (B := 1) (D := ‖ℓ.toContinuousLinearMap‖) fun x => by
    rw [one_mul]; exact (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.2 (ℓ.toContinuousLinearMap.le_opNorm x))

theorem lin_mul (h : Fast f) (ℓ : E →ₗ[ℝ] ℂ) : Fast fun x => ℓ x * f x :=
  h.mul ℓ.continuous_of_finiteDimensional (B := 1) (D := ‖ℓ.toContinuousLinearMap‖) fun x =>
    (ℓ.toContinuousLinearMap.le_opNorm x).trans (by linarith [add_one_le_exp (‖ℓ.toContinuousLinearMap‖ * ‖x‖)])

theorem comp_linear (h : Fast f) {e : E →ₗ[ℝ] E} (i : Function.Injective e) : Fast fun x => f (e x) := by
  obtain ⟨K, -, k⟩ := e.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 i)
  exact h.comp e.continuous_of_finiteDimensional (a := K) (b := 0) fun x => by simpa using k.le_mul_dist x 0

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrable (h : Fast f) : Integrable f μ := by
  obtain ⟨C, hC, k⟩ := h.bound' (Module.finrank ℝ E + 1)
  refine ((integrable_one_add_norm (μ := μ) (lt_add_one _)).const_mul C).mono' h.1.aestronglyMeasurable
    (.of_forall fun x => (k x).trans ?_)
  rw [mul_comm _ ‖x‖, Real.exp_mul]; gcongr C * ?_
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [add_one_le_exp ‖x‖]) (neg_nonpos.2 (by positivity))

theorem hasDerivAt (h : Fast f) (ℓ : E →ₗ[ℝ] ℂ) (s : Set E) (u : ℂ) :
    HasDerivAt (fun u => ∫ x in s, Complex.exp (u * ℓ x) * f x ∂μ)
      (∫ x in s, Complex.exp (u * ℓ x) * (ℓ x * f x) ∂μ) u := by
  have b : Fast fun x => (exp ((‖u‖ + 1) * ‖ℓ.toContinuousLinearMap‖ * ‖x‖) : ℝ) * (ℓ x * f x) :=
    (h.lin_mul ℓ).mul (by fun_prop) (B := 1) (D := (‖u‖ + 1) * ‖ℓ.toContinuousLinearMap‖) fun x => by
      rw [Complex.norm_real, norm_of_nonneg (exp_pos _).le, one_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun u x => Complex.exp (u * ℓ x) * (ℓ x * f x))
    (Metric.closedBall_mem_nhds u one_pos) (.of_forall fun v => (h.exp_mul (v • ℓ)).1.aestronglyMeasurable)
    (h.exp_mul (u • ℓ)).integrable.restrict ((h.lin_mul ℓ).exp_mul (u • ℓ)).1.aestronglyMeasurable
    (.of_forall fun x v hv => ?_) (b.integrable (μ := μ)).norm.restrict (.of_forall fun x v _ => ?_)).2
  · rw [norm_mul, norm_mul _ (ℓ x * f x), Complex.norm_real, norm_of_nonneg (exp_pos _).le, mul_assoc]; gcongr
    exact (Complex.norm_exp_le_exp_norm _).trans
      (exp_le_exp.2 (norm_mul_le_of_le (norm_le_of_mem_closedBall hv) (ℓ.toContinuousLinearMap.le_opNorm x)))
  · simpa [mul_assoc] using (hasDerivAt_mul_const (x := v) (ℓ x)).cexp.mul_const (f x)

end Fast

variable {Λ : Type*} [Countable Λ] [MeasurableSpace E] [BorelSpace E] {e : Λ → E} {D D' : Set E}

structure Tiles (e : Λ → E) (D : Set E) : Prop where
  measurable : MeasurableSet D
  unique (x) : ∃! n, x - e n ∈ D

variable {μ : Measure E} [μ.IsAddRightInvariant] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Tiles.hasSum (h : Tiles e D) {g : E → V} (i : Integrable g μ) :
    HasSum (fun n => ∫ x in D, g (x + e n) ∂μ) (∫ x, g x ∂μ) := by
  have := hasSum_integral_iUnion (s := fun n => (· - e n) ⁻¹' D) (fun n => measurable_sub_const _ h.1)
    (fun n m k => Set.disjoint_left.2 fun x a b => k ((h.2 x).unique a b)) i.integrableOn
  rw [(Set.iUnion_eq_univ_iff (f := fun n => (· - e n) ⁻¹' D)).2 fun x => (h.2 x).exists, Measure.restrict_univ] at this
  refine this.congr_fun fun n => ?_
  rw [← (measurePreserving_add_right μ (e n)).setIntegral_preimage_emb (measurableEmbedding_addRight _) g]
  simp [Set.preimage_preimage]

theorem Tiles.integral_tsum (h : Tiles e D) (i : Integrable g μ) : ∫ x in D, ∑' n, g (x + e n) ∂μ = ∫ x, g x ∂μ :=
  (hasSum_integral_of_summable_integral_norm (fun n => (i.comp_add_right (e n)).restrict)
    (h.hasSum i.norm).summable).unique (h.hasSum i)

end GaussianFoundations.HeckeCharacters₂
end
end

