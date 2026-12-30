import Conjectures.Bsd.PortErStripZeroFree.L016
import Conjectures.Bsd.PortErStripZeroFree.L021
import Conjectures.Bsd.PortErStripZeroFree.L022
import Conjectures.Bsd.PortErStripZeroFree.L027
import Conjectures.Bsd.PortErStripZeroFree.L031

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CategoriesAndStructures/InfiniteProduct.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory MonoidalCategory Lin.Sub Statement Filter
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {J ι κ : Type} [Finite ι] [Finite κ] {U : J → C} {a : J} {l l' m n s : List J} {A B S W W' : C} {L L' : Lin} [Ranked L] [Ranked L']

theorem constant_of_inj (h : IsConstant W) {f : ι → (A ⟶ W)} (hf : Function.Injective (ev f)) (d : degree A = 0) : IsConstant A :=
  constant_iff.2 ⟨bundle_of_inj h.1 hf, d, (isQuot_im hf).near_iff.2 fun Z _ _ => by simpa using dgr_nonpos_of_isConstant h Z⟩

theorem spectator_word (h : ∀ a, Spectator (U a)) : ∀ l, Spectator (word U l)
  | [] => .unit
  | a :: l => (h a).tensor (spectator_word h l)

def Chart.pull (c : Chart L W) (u : W' ⟶ W) [IsIso u] : Chart L W' := ⟨c.toHom.comp (pushHom u),
  ⟨constant_of_inj c.spec.const (ev_unit_inj u) ((adds_iso _ u).trans c.spec.degree), (adds_iso _ u).trans c.spec.rank⟩, by simp⟩

@[simp] theorem Chart.pull_apply (c : Chart L W) (u : W' ⟶ W) [IsIso u] (X : SumSubobject W' ι) : c.pull u X = c (push u X) := rfl

theorem push_sw_up_up (X : SumSubobject W ι) : push (sw A B W) (up A (up B X)) = up B (up A X) := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [up_im, push_im]; exact im_eq_im (sw A B E) fun _ => whiskerLeft_comp_tensorSwap ..

variable (U s) in
inductive Stands (Y : SumSubobject (word U s) ι) : ∀ l, SumSubobject (word U l) ι → Prop
  | base {l : List J} {f X} : Canon U l s f → push f X = Y → Stands Y l X
  | step (a : J) {l : List J} {X} : Stands Y (a :: l) (up (U a) X) → Stands Y l X

namespace Stands
variable {Y Y' : SumSubobject (word U s) ι} {X : SumSubobject (word U l) ι}

theorem subperm (h : Stands U s Y l X) : l.Subperm s := by
  induction h with
  | base c => exact c.perm.subperm
  | step a _ h => exact (List.sublist_cons_self ..).subperm.trans h

theorem canon {f X'} (h : Stands U s Y l X) (c : Canon U l' l f) (e : push f X' = X) : Stands U s Y l' X' := by
  induction h generalizing l' with
  | base c' e' => exact .base (c.trans c') (by rw [← push_push, e, e'])
  | step a _ h => exact .step a (h (c.cons a) (by rw [← e, up_push]))

theorem cons (h : Stands U s Y l X) (m : a ∈ s) (n : a ∉ l) : Stands U s Y (a :: l) (up (U a) X) := by
  induction h with
  | base c => exact (n (c.perm.symm.subset m)).elim
  | step b k h =>
    obtain rfl | e := eq_or_ne a b
    exacts [k, .step b ((h (by simp [e, n])).canon (.swap ..) (push_sw_up_up _))]

theorem unique (d : s.Nodup) (h : Stands U s Y l X) (k : Stands U s Y' l X) : Y = Y' := by
  have new {a l X Y} (h : Stands (ι := ι) U s Y (a :: l) X) : a ∈ s ∧ a ∉ l :=
    ⟨h.subperm.subset (by simp), h.subperm.elim fun _ p => (p.1.nodup (p.2.nodup d)).notMem⟩
  induction h with
  | base c e =>
    cases k with
    | base c' e' => rw [← e, ← e', c.unique c' d]
    | step a k => exact ((new k).2 (c.perm.symm.subset (new k).1)).elim
  | step a h ih => exact ih (k.cons (new h).1 (new h).2)

theorem exists_chart (sp : ∀ a, Spectator (U a)) (c : Chart L (word U s)) (p : (m ++ l).Perm s) :
    ∃ e : Chart L (word U l), ∀ {ι : Type} [Finite ι] (X : SumSubobject (word U l) ι), ∃ Y, Stands U s Y l X ∧ c Y = e X := by
  induction m generalizing l with
  | nil =>
    obtain ⟨f, k⟩ := exists_canon U (l := l) p
    have := k.isIso
    exact ⟨c.pull f, fun X => ⟨_, .base k rfl, rfl⟩⟩
  | cons a m h =>
    obtain ⟨e, h⟩ := h (l := a :: l) (List.perm_middle.trans p)
    have b := spectator_word sp l
    exact ⟨⟨e.toHom.comp (upHom (sp a) b.bundle), b, fun X => (e.rk_eq _).trans (subobjectRank_up (sp a) b.bundle X)⟩,
      fun X => (h (up (U a) X)).imp fun Y h => ⟨.step a h.1, h.2⟩⟩

end Stands

theorem exists_append (d : l.Nodup) (h : l ⊆ s) : ∃ m, (m ++ l).Perm s := by
  classical exact ⟨_, List.perm_append_comm.trans (List.subperm_append_diff_self_of_count_le fun a _ => (d.subperm h).count_le a)⟩

variable (U L) in
structure Cocone where
  φ (l : List J) : l.Nodup → Chart L (word U l)
  cons {ι : Type} [Finite ι] {a : J} {l : List J} (h h') (X : SumSubobject (word U l) ι) : φ (a :: l) h (up (U a) X) = φ l h' X
  canon {ι : Type} [Finite ι] {l l' : List J} {f} (h' h) (X : SumSubobject (word U l) ι) : Canon U l l' f → φ l' h' (push f X) = φ l h X

theorem exists_cocone (sp : ∀ a, Spectator (U a)) : ∃ (L : Lin) (_ : Ranked L), Nonempty (Cocone U L) := by
  classical
  let r (s : Finset J) := (spectator_word sp s.toList).prerank
  let c s : Chart (r s).Quot (word U s.toList) := ⟨(r s).proj, spectator_word sp _, (r s).rk_proj⟩
  let 𝒰 : Ultrafilter (Finset J) := .of atTop
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists 𝒰 fun s => (r s).Quot
  let v {ι} [Finite ι] l (X : SumSubobject (word U l) ι) s := c s (Classical.epsilon (Stands U s.toList · l X))
  have hv {ι} [Finite ι] {l} {X : SumSubobject (word U l) ι} {s Y} (h : Stands U s.toList Y l X) : v l X s = c s Y :=
    congrArg (c s ·) ((Classical.epsilon_spec (p := (Stands U s.toList · l X)) ⟨Y, h⟩).unique s.nodup_toList h)
  clear_value v
  have ev {l : List J} (d : l.Nodup) : ∀ᶠ s in 𝒰, ∃ e : Chart (r s).Quot (word U l),
      ∀ {ι : Type} [Finite ι] (X : SumSubobject (word U l) ι), v l X s = e X ∧ ∃ Y, Stands U s.toList Y l X := by
    refine Ultrafilter.of_le _ ((eventually_ge_atTop l.toFinset).mono fun s h => ?_)
    obtain ⟨m, p⟩ := exists_append d (s := s.toList) fun a m => by simpa using h (List.mem_toFinset.2 m)
    exact (Stands.exists_chart sp (c s) p).imp fun e h ι _ X => (h X).elim fun Y h => ⟨(hv h.1).trans h.2, Y, h.1⟩
  refine ⟨L, _, ⟨fun l d => ⟨.mk' (fun X => Λ.lim (v l X)) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, spectator_word sp l, fun X => ?_⟩,
    fun h _ X => ?_, fun h _ X k => ?_⟩⟩
  · exact (Λ.lim_congr ((ev d).mono fun s ⟨e, h⟩ => by simp [h])).trans (Λ.lim_inf trivial trivial)
  · exact (Λ.lim_congr ((ev d).mono fun s ⟨e, h⟩ => by simp [h])).trans (Λ.lim_map _ trivial)
  · exact (Λ.lim_congr ((ev d).mono fun s ⟨e, h⟩ => by simp [h])).trans (Λ.lim_comap _ trivial)
  · exact tendsto_nhds_unique (Λ.tendsto_rk _) (tendsto_const_nhds.congr' ((ev d).mono fun s ⟨e, h⟩ => by simp [h]))
  · exact Λ.lim_congr ((ev h).mono fun s ⟨e, h⟩ => (h _).2.elim fun Y h => (hv h).trans (hv (.step _ h)).symm)
  · exact Λ.lim_congr ((ev h).mono fun s ⟨e, h⟩ => (h _).2.elim fun Y h => (hv h).trans (hv (h.canon k rfl)).symm)

namespace Cocone
variable (K : Cocone U L)

theorem join_right {f} (j : Join U m l n f) (h h') (X : SumSubobject (word U l) ι) : K.φ n h (push f (up _ X)) = K.φ l h' X := by
  obtain ⟨E, g, -, rfl⟩ := exists_im X
  induction j with
  | nil l => rw [up_im, push_im, im_eq_im (λ_ E).hom (f := g) (by simp)]
  | cons a j ih =>
    rw [← ih h.of_cons h', ← K.cons h]; simp only [up_im, push_im]
    congr 1; exact im_eq_im (α_ _ _ _).hom (by simp)

theorem join_left (m l : List J) : ∃ n f, Join U m l n f ∧
    ∀ {ι : Type} [Finite ι] (h h') {A} (g : ι → (A ⟶ word U m)), K.φ n h (im fun i => g i ▷ _ ≫ f) = K.φ m h' (im g) := by
  induction l with
  | nil => exact ⟨_, _, join_nil m, fun h _ A g => by rw [im_eq_im (ρ_ A).hom (f := g) (by simp)]⟩
  | cons a l ih =>
    obtain ⟨n, f, j, ih⟩ := ih
    obtain ⟨n', f', u, j, c, e⟩ := j.insert a
    refine ⟨n', f', j, fun h h' A g => ?_⟩
    have d := c.perm.nodup h
    rw [← ih d.of_cons h', ← K.cons d, ← K.canon d h _ c]; simp only [up_im, push_im]
    congr 1; refine im_eq_im (sw A (U a) _) fun i => ?_
    simpa [e] using ((tensorSwap_naturality_assoc (g i) (𝟙 (U a)) (𝟙 _))) (U a ◁ f)

theorem exists_move (sp : ∀ a, Spectator (U a)) (h : l.Nodup) (h' : s.Nodup) (sub : l ⊆ s) : ∃ (S : C) (f : S ⊗ word U l ⟶ word U s),
    Spectator S ∧ IsIso f ∧ ∀ {L : Lin} [Ranked L] (K : Cocone U L) {ι : Type} [Finite ι] (X : SumSubobject _ ι), K.φ s h' (push f (up S X)) = K.φ l h X := by
  obtain ⟨m, p⟩ := exists_append h sub
  obtain ⟨n, f, j⟩ : ∃ n f, Join U m l n f := ⟨_, exists_join U m l⟩
  rw [← j.eq] at p
  obtain ⟨g, c⟩ := exists_canon U p
  have := c.isIso; have := j.isIso
  exact ⟨_, f ≫ g, spectator_word sp m, inferInstance, fun K ι _ X => by rw [← push_push, K.canon _ (p.symm.nodup h') _ c, K.join_right j]⟩

def renamed {g : J → J} (i : g.Injective) (e : ∀ a, U a = U (g a)) : Cocone U L := by
  refine ⟨fun l h => (K.φ (l.map g) (h.map i)).pull (eqToHom (word_map e l)), fun {ι _ a l} h h' X => ?_, fun {ι _ l l' f} h' h X c => ?_⟩
  · have key {A B W W' : C} (p : A = B) (q : W = W') (X : SumSubobject W ι) :
        push (eqToHom (congrArg₂ (fun A B : C => A ⊗ B) p q)) (up A X) = up B (push (eqToHom q) X) := by subst p q; simp
    exact (congrArg (K.φ (g a :: l.map g) (h.map i) ·) (key (e a) (word_map e l) X)).trans (K.cons ..)
  · obtain ⟨f', c, k⟩ := c.map e
    rw [Chart.pull_apply, Chart.pull_apply, ← K.canon (h'.map i) _ _ c, (conj_eqToHom_iff_heq f f' (word_map e l) (word_map e l')).2 k]; simp

theorem cast_eq {h k} (e : l = m) (p : W = word U l) (q) (X : SumSubobject W ι) : K.φ l h (push (eqToHom p) X) = K.φ m k (push (eqToHom q) X) := by
  subst e; rfl

def Has (l : List J) (Y : L.Sub ι) : Prop := ∃ h X, K.φ l h X = Y

variable (sp : ∀ a, Spectator (U a))
include sp

variable {K} in
theorem Has.mono {Y : L.Sub ι} (h : K.Has l Y) (d : s.Nodup) (sub : l ⊆ s) : K.Has s Y := by
  obtain ⟨h, X, rfl⟩ := h
  obtain ⟨S, f, -, -, e⟩ := exists_move sp h d sub
  exact ⟨d, _, e K X⟩

omit sp in
theorem exists_union (l m : List J) : ∃ s : List J, s.Nodup ∧ l ⊆ s ∧ m ⊆ s := by
  classical exact ⟨(l ++ m).dedup, List.nodup_dedup _, fun _ h => by simp [h], fun _ h => by simp [h]⟩

def range : Class L where
  Mem Y := ∃ l, K.Has l Y
  top := ⟨[], .nil, ⊤, by simp⟩
  inf := fun ⟨l, h⟩ ⟨m, k⟩ => by
    obtain ⟨s, d, a, b⟩ := exists_union l m
    obtain ⟨⟨_, X, rfl⟩, _, Y, rfl⟩ := And.intro (h.mono sp d a) (k.mono sp d b)
    exact ⟨s, d, _, Hom.map_inf ..⟩
  map := fun ⟨l, h, X, e⟩ => ⟨l, h, _, e ▸ Hom.map_map ..⟩
  comap := fun ⟨l, h, X, e⟩ => ⟨l, h, _, e ▸ Hom.map_comap ..⟩

end Cocone

variable (U L) in
structure Colimit extends Cocone U L where
  spec (a : J) : Spectator (U a)
  onto {ι : Type} [Finite ι] (Y : L.Sub ι) : ∃ l, toCocone.Has l Y

theorem exists_colimit (sp : ∀ a, Spectator (U a)) : ∃ (L : Lin) (_ : Ranked L), Nonempty (Colimit U L) := by
  obtain ⟨L, _, ⟨K⟩⟩ := exists_cocone sp
  let R := K.range sp
  have this (l h) : ∃ c : Chart R.lin (word U l), ∀ {ι : Type} [Finite ι] (X : SumSubobject _ ι), R.incl (c X) = K.φ l h X :=
    ⟨⟨.mk' (fun X => R.toLin (K.φ l h X) ⟨l, h, X, rfl⟩) (fun _ _ => R.incl_eq_iff.1 (Hom.map_inf (K.φ l h).toHom ..))
      (fun _ _ => R.incl_eq_iff.1 ((K.φ l h).map_map ..)) fun _ _ => R.incl_eq_iff.1 ((K.φ l h).map_comap ..), (K.φ l h).spec, (K.φ l h).rk_eq⟩, fun _ => rfl⟩
  choose φ e using this
  exact ⟨R.lin, inferInstance, ⟨⟨φ, fun h h' X => R.incl_eq_iff.1 (by rw [e, e, K.cons]), fun _ _ X c => R.incl_eq_iff.1 (by rw [e, e, K.canon _ _ _ c])⟩,
    sp, fun Y => (R.incl_mem Y).imp fun l ⟨h, X, k⟩ => ⟨h, X, R.incl_eq_iff.1 (by rw [e, k])⟩⟩⟩

namespace Colimit
variable (K : Colimit U L)

theorem exists_emb (K' : Cocone U L') : ∃ θ : Emb L L', ∀ {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι), θ (K.φ l h X) = K'.φ l h X := by
  have {ι : Type} [Finite ι] (Y : L.Sub ι) : ∃ Y', ∀ l h X, K.φ l h X = Y → Y' = K'.φ l h X := by
    obtain ⟨l, h, X, rfl⟩ := K.onto Y
    refine ⟨K'.φ l h X, fun m k Y e => ?_⟩
    obtain ⟨s, d, a, b⟩ := Cocone.exists_union l m
    obtain ⟨⟨_, _, -, -, a⟩, _, _, -, -, b⟩ := And.intro (Cocone.exists_move K.spec h d a) (Cocone.exists_move K.spec k d b)
    replace e := e.symm
    rw [← a, ← b, ← dist_eq_zero, dist_eq_rk, ← Hom.map_sup, ← Hom.map_inf, Chart.rk_eq, Chart.rk_eq] at e ⊢; exact e
  choose θ h using @this
  have e {ι : Type} [Finite ι] (l d) (X : SumSubobject _ ι) := h _ l d X rfl
  refine ⟨⟨.mk' θ (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => show rk (θ X) = _ from ?_⟩, e⟩
  · obtain ⟨l, d, Z, k⟩ := K.onto (X.prod Y)
    rw [show X = K.φ l d (Z.map .fst) by simp [k], show Y = K.φ l d (Z.map .snd) by simp [k], ← Hom.map_inf, e, e, e, Hom.map_inf]
  all_goals obtain ⟨l, d, X, rfl⟩ := K.onto X
  · rw [← Hom.map_map, e, e, Hom.map_map]
  · rw [← Hom.map_comap, e, e, Hom.map_comap]
  · simp [e]

def atlas : Atlas C L where
  Mem {W} c := ∃ (l : List J) (h : l.Nodup) (f : W ⟶ word U l) (_ : IsIso f), c = (K.φ l h).pull f
  cover Y := by obtain ⟨l, h, X, rfl⟩ := K.onto Y; exact ⟨_, _, X, ⟨l, h, 𝟙 _, inferInstance, rfl⟩, by simp⟩
  directed := by
    rintro W W' _ _ ⟨l, h, f, _, rfl⟩ ⟨m, k, g, _, rfl⟩
    obtain ⟨s, d, a, b⟩ := Cocone.exists_union l m
    have key {W l} h (f : W ⟶ word U l) [IsIso f] (a : l ⊆ s) : ((K.φ l h).pull f).ExtendsBySpectator ((K.φ s d).pull (𝟙 _)) := by
      obtain ⟨S, u, sp, _, e⟩ := Cocone.exists_move K.spec h d a
      exact ⟨S, S ◁ f ≫ u, sp, inferInstance, fun X => by simp [← e, up_push]⟩
    exact ⟨_, _, ⟨s, d, 𝟙 _, inferInstance, rfl⟩, key h f a, key k g b⟩

theorem exists_rename {g : J → J} (i : g.Injective) (e : ∀ a, U a = U (g a)) : ∃ θ : Emb L L, ∀ {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι),
    θ (K.φ l h X) = K.φ (l.map g) (h.map i) (push (eqToHom (word_map e l)) X) := K.exists_emb (K.renamed i e)

end Colimit
end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/StructureOfCategory.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι κ : Type} [Finite ι] [Finite κ] {W W' : C} {L : Lin} [Ranked L] (τ : Twists C P)

def IsProd (c : Chart L W) (c' : Chart L W') (d : Chart L (W ⊗ W')) : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ] (X : SumSubobject W ι) (Y : SumSubobject W' κ), (c X).tens (c' Y) = d (Bridge.tensor X Y)

variable {c : Chart L W} {c' : Chart L W'} {d : Chart L (W ⊗ W')}

theorem isProd_of_le (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (X : SumSubobject W ι) (Y : SumSubobject W' κ), d (Bridge.tensor X Y) ≤ (c X).tens (c' Y)) : IsProd c c' d := by
  intro ι κ _ _ X Y
  have b := c.spec.bundle; have b' := c'.spec.bundle
  refine (eq_of_le_of_rk_le (h X Y) ?_).symm
  obtain ⟨Z, l, r, s⟩ := exists_sat (le_top (a := X))
  have e := eq_of_le_of_rk_le (h Z (⊤ : SumSubobject W' κ)) (by simp [subobjectRank_tensor b b', c'.spec.rank, mul_comm])
  have e' := eq_of_le_of_rk_le (h (⊤ : SumSubobject W ι) Y) (by simp [subobjectRank_tensor b b', c.spec.rank])
  simp only [Lax.map_top, tens_top, top_tens] at e e'
  rw [eq_of_le_of_rk_le (c.mono l) (by simp [r]), tens, ← e, ← e', ← d.map_inf, d.rk_eq, d.rk_eq]
  have m := size_modular rank (Bridge.tensor Z ⊤) (Bridge.tensor ⊤ Y)
  have t := (size_tensor b b' s (le_top (a := Y))).1
  simp only [subobjectRank_tensor b b', ← r] at m t ⊢; linarith

theorem Cocone.isProd {J : Type} {U : J → C} (K : Cocone U L) {l m s f} [IsIso f] (j : Join U l m s f) (h k n) (u : W ⟶ word U l) (v : W' ⟶ word U m)
    [IsIso u] [IsIso v] : IsProd ((K.φ l h).pull u) ((K.φ m k).pull v) ((K.φ s n).pull ((u ⊗ₘ v) ≫ f)) := by
  obtain ⟨s', f', j', e⟩ := K.join_left l m
  obtain rfl := j.eq.trans j'.eq.symm
  obtain rfl := j.unique j'
  refine isProd_of_le fun X Y => ?_
  obtain ⟨⟨A, x, -, rfl⟩, B, y, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  simp only [Chart.pull_apply, im_tensor, push_im]
  refine le_inf (le_inter_iff.2 fun i => ?_) (le_inter_iff.2 fun i => ?_)
  · rw [← e n h]; refine Lax.le_comap _ (map_le_iff.1 ?_)
    rw [map_im]; exact im_le_im (A ◁ (y i ≫ v)) fun _ => by
      simp only [Mat.pull_app]; rw [tensorHom_comp_tensorHom_assoc, tensorHom_def'_assoc]
  · rw [← K.join_right j n k]; refine Lax.le_comap _ (map_le_iff.1 ?_)
    rw [map_im, up_im, push_im]; exact im_le_im ((x i ≫ u) ▷ B) fun _ => by
      simp only [Mat.pull_app]; rw [tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def_assoc]

namespace Atlas
variable (𝒜 : Atlas C L)

theorem atlasDegree_tens (m : 𝒜.Mem c) (m' : 𝒜.Mem c') (md : 𝒜.Mem d) (p : IsProd c c' d) (D : ι → DivisorGroup P) (E : κ → DivisorGroup P) (X Y) :
    𝒜.chartDegree τ (fun p => D p.1 + E p.2) ((c X).tens (c' Y)) = rk (c' Y) * 𝒜.chartDegree τ D (c X) + rk (c X) * 𝒜.chartDegree τ E (c' Y) := by
  have b := c.spec.bundle; have b' := c'.spec.bundle
  obtain ⟨⟨N, h⟩, M, k⟩ := And.intro (exists_bound D) (exists_bound E)
  obtain ⟨⟨X, s, e⟩, Y, s', e'⟩ := And.intro (c.exists_sat τ h X) (c'.exists_sat τ k Y)
  rw [← e, ← e', p, 𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m' k s',
    𝒜.atlasDegree_chart_of_sat τ md (fun p : ι × κ => add_le_add (h p.1) (k p.2)) (ambient_tensor_ambient (W := W) (W' := W') τ h k ▸ s.tensor' b b' s')]
  simp [subobjectRank_tensor b b', degree_tensor₂ b b']; ring

def Near (D : ι → DivisorGroup P) (Y' Y : L.Sub ι) (a m : ℝ) : Prop :=
  ∀ X, Y' ≤ X → X ≤ Y → 𝒜.chartDegree τ D X - 𝒜.chartDegree τ D Y' ≤ a * (rk X - rk Y') + m

theorem near_iff (m : 𝒜.Mem c) {D : ι → DivisorGroup P} {N X' X Q} (h : ∀ i, D i ≤ N) (s' : Sat X' (amb W τ D N)) (s : Sat X (amb W τ D N))
    (q : IsQuot X' X Q) (a r : ℝ) : 𝒜.Near τ D (c X') (c X) a r ↔ Bridge.Near Q (a - dd N) r := by
  refine ⟨fun n => q.near_iff.2 fun Z l l' => ?_, fun n Z l l' => ?_⟩
  · have := n _ (c.mono l) (c.mono l')
    rw [𝒜.atlasDegree_chart_of_sat τ m h s', c.rk_eq, c.rk_eq] at this; linarith [𝒜.le_atlasDegree_chart τ m h (l'.trans s.le)]
  have b := c.spec.bundle
  obtain ⟨V, d, Z₀, m', ⟨S, f, sp, _, e⟩, rfl⟩ := 𝒜.exists_le m Z
  obtain ⟨Z, t, e'⟩ := (d.pull f).exists_sat τ h (push (inv f) Z₀)
  simp only [Chart.pull_apply, push_push, IsIso.inv_hom_id, push_id] at e'
  have u {X} (s : Sat X (amb W τ D N)) : Sat (up S X) (amb _ τ D N) := by rw [amb, ← up_lat]; exact s.times sp.bundle b ⊤
  rw [← e', ← e] at l l'
  have := ((isQuot_top S).times sp.bundle b q).near_iff.1 (sp.near (q.bundle_iff.2 (s'.mono q.le s.le)) n) Z
    ((d.pull f).le_of_sat t (u s').le l) ((d.pull f).le_of_sat (u s) t.le l')
  rw [← e', 𝒜.atlasDegree_chart_of_sat τ m h s', 𝒜.atlasDegree_chart_of_sat τ m' h (by rw [amb, ← push_lat f]; exact t.push f)]
  simp only [← up.eq_1, subobjectRank_up sp b, degree_up₂ sp b, size_push, Chart.rk_eq] at this ⊢; linarith

theorem slopes_tens (m : 𝒜.Mem c) (m' : 𝒜.Mem c') (md : 𝒜.Mem d) (p : IsProd c c' d) (D : ι → DivisorGroup P) (E : κ → DivisorGroup P) {X' X Y' Y}
    (hX' : ∃ Z, c Z = X') (hX : ∃ Z, c Z = X) (hY' : ∃ Z, c' Z = Y') (hY : ∃ Z, c' Z = Y) (l : X' ≤ X) (l' : Y' ≤ Y) :
    let F (p : ι × κ) := D p.1 + E p.2
    𝒜.chartDegree τ F (X'.tens Y ⊔ X.tens Y') = 𝒜.chartDegree τ F (X'.tens Y) + 𝒜.chartDegree τ F (X.tens Y') - 𝒜.chartDegree τ F (X'.tens Y') ∧
      ∀ a b r r', 𝒜.Near τ D X' X a r → 𝒜.Near τ E Y' Y b r' →
        𝒜.Near τ F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b) ((rk Y - rk Y') * r + (rk X - rk X') * r') := by
  intro F
  have b := c.spec.bundle; have b' := c'.spec.bundle
  obtain ⟨⟨N, h⟩, M, k⟩ := And.intro (exists_bound D) (exists_bound E)
  obtain ⟨X', s', rfl⟩ : ∃ Z, Sat Z (amb W τ D N) ∧ c Z = X' := hX'.choose_spec ▸ c.exists_sat τ h _
  obtain ⟨X, s, rfl⟩ : ∃ Z, Sat Z (amb W τ D N) ∧ c Z = X := hX.choose_spec ▸ c.exists_sat τ h _
  obtain ⟨Y', t', rfl⟩ : ∃ Z, Sat Z (amb W' τ E M) ∧ c' Z = Y' := hY'.choose_spec ▸ c'.exists_sat τ k _
  obtain ⟨Y, t, rfl⟩ : ∃ Z, Sat Z (amb W' τ E M) ∧ c' Z = Y := hY.choose_spec ▸ c'.exists_sat τ k _
  have x := s'.mono (c.le_of_sat s s'.le l) s.le
  have y := t'.mono (c'.le_of_sat t t'.le l') t.le
  have f p : F p ≤ N + M := add_le_add (h p.1) (k p.2)
  have sat {X Y} (s : Sat X (amb W τ D N)) (t : Sat Y (amb W' τ E M)) : Sat (Bridge.tensor X Y) (amb _ τ F (N + M)) :=
    ambient_tensor_ambient (W := W) (W' := W') τ h k ▸ s.tensor' b b' t
  have span := (x.tensor b b' y).trans (sat s t)
  rw [p, p, p, p, ← d.map_sup]; constructor
  · rw [𝒜.atlasDegree_chart_of_sat τ md f span, 𝒜.atlasDegree_chart_of_sat τ md f (sat s' t), 𝒜.atlasDegree_chart_of_sat τ md f (sat s t'), 𝒜.atlasDegree_chart_of_sat τ md f (sat s' t')]
    have := size_tensor b b' x y.le
    simp only [subobjectRank_tensor b b', degree_tensor₂ b b'] at this ⊢
    linear_combination -this.2 - this.1 * dd (N + M)
  intro a a' r r'
  obtain ⟨⟨Q, q⟩, R, q'⟩ := And.intro (exists_quot x.le) (exists_quot y.le)
  rw [𝒜.near_iff τ m h s' s q, 𝒜.near_iff τ m' k t' t q', 𝒜.near_iff τ md f span (sat s t) (q.tensor b b' q')]
  simp only [Chart.rk_eq, ← q.size rank, ← q'.size rank, map_add, ← sub_add_sub_comm]
  exact .tensor (q.bundle_iff.2 x) (q'.bundle_iff.2 y)

end Atlas

theorem spectator_sum {Q : C} (h : IsConstant Q) (r : Nat.card ι * rank Q = 1) : Spectator (⨁ fun _ : ι => Q) := by
  have b := ev_biproduct (ι := ι) (W := Q)
  have e χ [Adds χ] : χ (⨁ fun _ : ι => Q) = Nat.card ι * χ Q := by rw [← size_im χ b.1, ← size_top, (top_le_iff (a := im _)).1 fun x _ => mem_im.2 (b.2 x)]
  exact ⟨constant_of_inj h b.1 (by rw [e degree, (constant_iff.1 h).2.1, mul_zero]), (e _).trans r⟩

variable (C ι) in
theorem exists_packing [Nonempty ι] : ∃ (W : C) (Φ : SumSubobject W (ι ⊕ Unit)), Spectator W ∧ IsPacking Φ ∧ (Bridge.size Statement.Numbers.degree) Φ = 0 := by
  obtain ⟨Q, h, r⟩ := Rules.exists_constant (C := C) (r := (Nat.card ι)⁻¹) (by positivity)
  have sp := spectator_sum (ι := ι) h (by rw [r]; exact mul_inv_cancel₀ (mod_cast Nat.card_pos.ne'))
  have b := ev_biproduct (ι := ι) (W := Q)
  let j := biproduct.ι (fun _ : ι => Q) (Classical.arbitrary ι)
  refine ⟨_, im (Sum.elim (fun i => biproduct.π (fun _ => Q) i ≫ j) fun _ => 𝟙 _), sp, ⟨⟨im fun _ => j, ?_⟩, ?_, ?_, ?_⟩,
    (size_im _ fun x y e => by simpa using congrFun e (.inr ())).trans sp.degree⟩
  · apply GaussianFoundations.Lin.Sub.ext; intro x; simp only [map_im, mem_pow, mem_im, Classical.skolem, b.2.exists]; simp [funext_iff]
  · simpa [map_im] using im_epi _
  · refine le_bot_iff.1 ?_
    rintro _ ⟨⟨x, rfl⟩, e⟩
    rw [b.1 (a₁ := x) (a₂ := 0) (funext fun i => by simpa using congrFun e i)]; simp
  · refine le_bot_iff.1 ?_
    rintro _ ⟨⟨x, rfl⟩, e⟩
    rw [show x = 0 by simpa using congrFun e ()]; simp

variable (C) in
abbrev factor (a : Site × {W : C // Spectator W}) : C := a.2

namespace Colimit
variable (K : Colimit (factor C) L)

def move (g : Equiv.Perm Site) : Emb L L := (K.exists_rename (g.injective.prodMap injective_id) fun _ => rfl).choose

theorem move_apply (g : Equiv.Perm Site) (l h) (X : SumSubobject _ ι) : K.move g (K.φ l h X) = K.φ (l.map (Prod.map g id))
    (h.map (g.injective.prodMap injective_id)) (push (eqToHom (word_map (U := factor C) (g := Prod.map g id) (fun _ => rfl) l)) X) :=
  (K.exists_rename (g.injective.prodMap injective_id) fun _ => rfl).choose_spec ..

def sites {α : Type} (l : List (Site × α)) : Set Site := Prod.fst '' {a | a ∈ l}

theorem countable_sites {α : Type} (l : List (Site × α)) : (sites l).Countable := (l.finite_toSet.image _).countable

theorem move_fixed {l} {Y : L.Sub ι} (h : K.Has l Y) (g : Equiv.Perm Site) (e : ∀ s ∈ sites l, g s = s) : K.move g Y = Y := by
  obtain ⟨h, X, rfl⟩ := h
  have : l.map (Prod.map g id) = l.map id := List.map_congr_left fun a m => Prod.ext (e _ ⟨a, m, rfl⟩) rfl
  rw [move_apply, K.cast_eq (k := h) (this.trans l.map_id) _ rfl]; simp

abbrev sited : Sited L where
  perm := K.move
  perm_one Y := (K.onto Y).elim fun _ h => K.move_fixed h 1 fun _ _ => rfl
  perm_mul g g' Y := by
    obtain ⟨l, h, X, rfl⟩ := K.onto Y
    simp only [move_apply, push_push, eqToHom_trans]; exact K.cast_eq (by rw [List.map_map]; rfl) ..
  exists_fixed Y := (K.onto Y).elim fun l h => ⟨_, countable_sites l, K.move_fixed h⟩

theorem exists_away {S A : Set Site} {Y : L.Sub ι} (h : letI := K.sited; On S Y) (a : A.Countable) (d : Disjoint A S) :
    ∃ l, K.Has l Y ∧ Disjoint A (sites l) := by
  obtain ⟨T, sub, t, e⟩ := h
  obtain ⟨l, h, X, rfl⟩ := K.onto Y
  obtain ⟨g, fix, k⟩ := exists_copy t ((countable_sites l).mono Set.sdiff_subset) a Set.disjoint_sdiff_right
  refine ⟨_, ⟨_, _, (K.move_apply g l h X).symm.trans (e g fix)⟩, Set.disjoint_right.2 ?_⟩
  rintro _ ⟨_, n, rfl⟩
  obtain ⟨a, m, rfl⟩ := List.mem_map.1 n
  by_cases p : a.1 ∈ T
  · simpa [fix _ p] using Set.disjoint_right.1 d (sub p)
  · exact Set.disjoint_right.1 k ⟨_, ⟨⟨a, m, rfl⟩, p⟩, rfl⟩

theorem mem_atlas (l h) : K.atlas.Mem ((K.φ l h).pull (𝟙 _)) := ⟨l, h, _, _, rfl⟩

theorem exists_prod {l m} (h k) (n : (l ++ m).Nodup) (u : W ⟶ word (factor C) l) (v : W' ⟶ word (factor C) m) [IsIso u] [IsIso v] :
    ∃ d, K.atlas.Mem d ∧ IsProd ((K.φ l h).pull u) ((K.φ m k).pull v) d := by
  obtain ⟨f, j⟩ := exists_join (factor C) l m
  have := j.isIso
  exact ⟨_, ⟨_, n, (u ⊗ₘ v) ≫ f, inferInstance, rfl⟩, K.isProd j h k n u v⟩

theorem split {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} (hX : letI := K.sited; On S X) (hY : letI := K.sited; On Sᶜ Y) :
    ∃ (W W' : C) (c : Chart L W) (c' : Chart L W') (d : _), K.atlas.Mem c ∧ K.atlas.Mem c' ∧ K.atlas.Mem d ∧ IsProd c c' d ∧
      (∃ Z, c Z = X) ∧ ∃ Z, c' Z = Y := by
  let _ := K.sited
  obtain ⟨T, sub, t, hY⟩ := On.exists_countable hY
  obtain ⟨l, ⟨h, X, rfl⟩, a⟩ := K.exists_away hX t (Set.subset_compl_iff_disjoint_right.1 sub)
  obtain ⟨m, ⟨k, Y, rfl⟩, b⟩ := K.exists_away hY (countable_sites l) a.symm
  obtain ⟨d, md, p⟩ := K.exists_prod h k (h.append k fun a p q => Set.disjoint_left.1 b ⟨a, p, rfl⟩ ⟨a, q, rfl⟩) (𝟙 _) (𝟙 _)
  exact ⟨_, _, _, _, d, K.mem_atlas l h, K.mem_atlas m k, md, p, ⟨X, by simp⟩, Y, by simp⟩

abbrev tensor : Tensor L where
  toSited := K.sited
  rk_tens h k := by
    obtain ⟨W, W', c, c', d, -, -, -, p, ⟨X, rfl⟩, Y, rfl⟩ := K.split h k
    rw [p]; simp [subobjectRank_tensor c.spec.bundle c'.spec.bundle]

theorem atlasDegree_move (g) (D : ι → DivisorGroup P) (Y) : K.atlas.chartDegree τ D (K.move g Y) = K.atlas.chartDegree τ D Y := by
  obtain ⟨N, h⟩ := exists_bound D
  obtain ⟨W, c, m, X, s, rfl⟩ := K.atlas.cover_sat τ Y h
  rw [K.atlas.atlasDegree_chart_of_sat τ m h s]
  obtain ⟨l, d, f, _, rfl⟩ := m
  rw [Chart.pull_apply, move_apply, push_push, ← Chart.pull_apply]
  exact K.atlas.atlasDegree_chart_of_sat τ ⟨_, _, _, _, rfl⟩ h s

def chart (s : Site) (h : Spectator W) : Chart L W := (K.φ [(s, ⟨W, h⟩)] (by simp)).pull (ρ_ W).inv

theorem chart_mem (s) (h : Spectator W) : K.atlas.Mem (K.chart s h) := ⟨_, _, _, _, rfl⟩

theorem invariant : @Invariant L K.sited (K.atlas.degrees τ) :=
  letI := K.sited; letI := K.atlas.degrees τ
  ⟨fun _ _ h => h, fun g _ _ => congrArg (-·) (K.atlasDegree_move τ g _ _), fun g D _ => congrArg₂ (· - ·) (K.atlasDegree_move τ g D _) (K.atlasDegree_move τ g _ _)⟩

theorem incompleteModel_tensor : @PreModel₂ L K.tensor (K.atlas.degrees τ) (K.invariant τ) := by
  let _ := K.tensor; let _ := K.atlas.degrees τ; have := K.invariant τ
  have e {ι} [Finite ι] (D : ι → L.Div) (Y) : deg D Y = K.atlas.chartDegree τ D Y := K.atlas.deg_eq τ D Y
  refine ⟨fun ι _ _ => ?_, fun D E S X Y h k _ _ => ?_, fun D E S X' X Y' Y h' h k' k _ _ _ _ l l' => ?_⟩
  · obtain ⟨W, Φ, sp, ⟨⟨Q, a⟩, b, f, i⟩, d⟩ := exists_packing C ι
    let c := K.chart (0 : ℝ) sp
    exact ⟨c Φ, ⟨⟨c Q, by simpa using congrArg (c ·) a⟩, by simpa using congrArg (c ·) b, by simpa using congrArg (c ·) f,
      by simpa using congrArg (c ·) i⟩, trivial, neg_eq_zero.2 (K.atlas.atlasDegree_zero_chart_eq_zero τ (K.chart_mem _ sp) d)⟩
  · obtain ⟨W, W', c, c', d, m, m', md, p, ⟨X, rfl⟩, Y, rfl⟩ := K.split h k
    simp only [e]; exact K.atlas.atlasDegree_tens τ m m' md p D E X Y
  · obtain ⟨W, W', c, c', d, m, m', md, p, ⟨A, a⟩, B, b⟩ := K.split ((On S).prod h' h) ((On Sᶜ).prod k' k)
    have := K.atlas.slopes_tens τ m m' md p D E ⟨A.map .fst, by simp [a]⟩ ⟨A.map .snd, by simp [a]⟩
      ⟨B.map .fst, by simp [b]⟩ ⟨B.map .snd, by simp [b]⟩ l l'
    simp only [SlopesNear, e]
    exact ⟨this.1, fun a b r r' h k Z _ => this.2 a b r r' (h · trivial) (k · trivial) Z⟩

end Colimit
end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/Codes.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι κ : Type} [Finite ι] [Finite κ] {W W' : C} {L : Lin} (τ : Twists C P) {X Y B : SumSubobject W ι} {V : DivisorGroup P}

def gap (T X Y : SumSubobject W ι) : ℝ := (Bridge.size Statement.Numbers.degree) ((X ⊔ T) ⊔ (Y ⊔ T)) - (Bridge.size Statement.Numbers.degree) ((X ⊔ T) ⊓ (Y ⊔ T))

theorem gap_eq (T X Y : SumSubobject W ι) : gap T X Y = 2 * (Bridge.size Statement.Numbers.degree) (X ⊔ Y ⊔ T) - (Bridge.size Statement.Numbers.degree) (X ⊔ T) - (Bridge.size Statement.Numbers.degree) (Y ⊔ T) := by
  rw [gap, sup_sup_distrib_right X Y]; linarith [size_modular degree (X ⊔ T) (Y ⊔ T)]

theorem distance_eq_gap (p : P) (Δ : ℝ) (X Y : Subobject W) : τ.distance p Δ X Y = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) (auxiliaryTransform X) (auxiliaryTransform Y) / Δ := by
  simp only [Twists.distance, gap, ← size_ofSubobject degree, (auxiliaryTransform (W := W)).map_sup, (auxiliaryTransform (W := W)).map_inf, ofSubobject_twist, (auxiliaryTransform (W := W)).map_top]

section
variable [Ranked L] (𝒜 : Atlas C L) {c : Chart L W}

theorem Chart.sat_inf (c : Chart L W) (s : Sat X ⊤) (t : Sat Y B) : Sat (X ⊓ Y) B := c.sat_iff.2 ⟨inf_le_right.trans t.le, fun _ l h =>
  le_inf (c.le_of_sat s le_top (h.trans (c.mono inf_le_left))) (c.le_of_sat t l (h.trans (c.mono inf_le_right)))⟩

theorem Chart.sat_comap (c : Chart L W) (s : Sat X ⊤) (f : Mat κ ι) : Sat (X.comap f) ⊤ :=
  c.sat_iff.2 ⟨le_top, fun _ _ h => map_le_iff.1 (c.le_of_sat s le_top (by simpa [map_le_iff] using h))⟩

theorem Atlas.vol_eq (m : 𝒜.Mem c) (s : Sat X ⊤) {D : ι → DivisorGroup P} (h : ∀ i, D i ≤ 0) :
    𝒜.chartDegree τ D (c X) - 𝒜.chartDegree τ (fun _ => 0) (c X) = (Bridge.size Statement.Numbers.degree) (amb W τ D 0) - (Bridge.size Statement.Numbers.degree) (X ⊔ amb W τ D 0) := by
  have := 𝒜.atlasDegree_chart_of_sat τ m h (c.sat_inf s (c.sat_iff.2 ⟨le_rfl, fun _ l _ => l⟩))
  rw [c.map_inf, c.chart_ambient_eq_top τ h, inf_top_eq, map_zero] at this
  linarith [𝒜.atlasDegree_zero_chart_of_sat τ m s, size_modular degree X (amb W τ D 0)]

theorem ambient_neg_eq_act_ideal (h : 0 ≤ V) : amb W τ (fun _ : ι => -V) 0 = act (ideal τ V) ⊤ := by
  simpa using (act_ideal_ambient τ (W := W) (fun _ : ι => le_refl (-V)) (neg_nonpos.2 h)).symm

theorem Atlas.lenAt_eq (m : 𝒜.Mem c) (s : Sat X ⊤) (h : 0 ≤ V) (f : Mat ι κ) : letI := 𝒜.degrees τ
    lenAt (L := L) V f (c X) = (Bridge.size Statement.Numbers.degree) (X.map f ⊔ act (ideal τ V) ⊤) - (Bridge.size Statement.Numbers.degree) (act (ideal τ V) ⊤ : SumSubobject W κ) := by
  have e : X.map (.pair 1 f) = X.comap .fst ⊓ ker (f.comp .fst - .snd) := le_antisymm (map_le_iff.2 fun x h => by simpa using h)
    fun x h => ⟨_, h.1, by simpa [funext_iff, sub_eq_zero] using (mem_inf.1 h).2⟩
  have := 𝒜.vol_eq τ m (e ▸ c.sat_inf_ker (c.sat_comap s .fst) _) (D := Sum.elim (fun _ => 0) fun _ => -V) (by simp [h])
  have k (T : SumSubobject W κ) : X.map (.pair (1 : Mat ι ι) f) ⊔ .prod ⊤ T = .prod ⊤ (X.map f ⊔ T) := by
    have := comap_map .snd (X.map (.pair (1 : Mat ι ι) f) ⊔ .prod ⊤ T)
    rw [comap_snd, Lin.Sub.ker, comap_snd, sup_assoc, ← prod_sup, Lin.Sub.map_sup, map_map, show Mat.snd.comp (.pair 1 f) = f by apply GaussianFoundations.Mat.ext; intro _ _; simp] at this
    simpa using this.symm
  rw [ambient_sum_elim, ambient_self_eq_top, ambient_neg_eq_act_ideal τ h, k, size_prod, size_prod, c.map_map] at this
  exact (congrArg (-·) this).trans (by ring)

theorem Atlas.distAt_eq (m : 𝒜.Mem c) (s : Sat X ⊤) (t : Sat Y ⊤) (p : P) {Δ : ℝ} (h : 0 < Δ) :
    letI := 𝒜.degrees τ; distAt (L := L) (Δ • prime p : DivisorGroup P) (c X) (c Y) = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) X Y / Δ := by
  let _ := 𝒜.degrees τ
  have v : 0 ≤ Δ • prime p := fun q => mul_nonneg h.le (Finsupp.single_nonneg.2 zero_le_one q)
  have r {X : SumSubobject W ι} (s : Sat X ⊤) := 𝒜.vol_eq τ m s (D := fun _ => 0 + -(Δ • prime p)) (by simp [v])
  simp only [𝒜.chartDegree_add] at r
  simp only [zero_add, ambient_neg_eq_act_ideal τ v, ideal_prime τ p h, map_neg, map_smul, dd_prime_eq_one, smul_eq_mul] at r
  have d : ddeg (L := L) (Δ • prime p : DivisorGroup P) = Δ := (map_smul dd Δ (prime p)).trans (by simp)
  rw [distAt, d, ← c.map_prod, 𝒜.lenAt_eq τ m (X := .prod _ _) (c.sat_inf (c.sat_comap s _) (c.sat_comap t _)) v, ← Lin.Sub.sup_eq_map, ideal_prime τ p h, gap_eq]
  field_simp; linarith [r s, r t]

end

structure Realizes [World L] (δ : PrimeDivisors L P) (c : Chart L W) : Prop where
  bdl {ι : Type} [Finite ι] (X : SumSubobject W ι) : Bdl (c X)
  ht_eq {ι : Type} [Finite ι] {X : SumSubobject W ι} : Sat X ⊤ → ht (c X) = -(Bridge.size Statement.Numbers.degree) X
  distAt_eq {ι : Type} [Finite ι] {X Y : SumSubobject W ι} (p : P) {Δ : ℝ} : Sat X ⊤ → Sat Y ⊤ → 0 < Δ →
    distAt (Δ • δ.div p) (c X) (c Y) = gap (act (auxiliaryTransform (τ.O p Δ)) ⊤) X Y / Δ

def Chart.comp {L' : Lin} [Ranked L] [Ranked L'] (c : Chart L W) (e : Emb L L') : Chart L' W :=
  ⟨e.toHom.comp c.toHom, c.spec, fun X => (e.rk_eq _).trans (c.rk_eq X)⟩

theorem Atlas.exists_realizes {L' : Lin} [Sited L] [World L'] (𝒜 : Atlas C L) : letI := 𝒜.degrees τ
    ∀ e : Ext L L', ∃ δ, ∀ {W : C} {c : Chart L W}, 𝒜.Mem c → Realizes τ δ (c.comp e.toEmb) := by
  let _ := 𝒜.degrees τ
  intro e
  let δ : PrimeDivisors L' P := ⟨fun p => e.div (prime p), fun p => e.div_nonneg (Finsupp.single_nonneg.2 zero_le_one),
    fun p => (e.divisorDegree_div _).trans (dd_prime_eq_one p), fun {p q} h => (e.div_inf ..).symm.trans <| (congrArg _ (Subtype.ext <| funext fun r => by
      change min (Finsupp.single p (1 : ℝ) r) (Finsupp.single q 1 r) = 0
      by_cases a : r = p <;> by_cases b : r = q <;> simp_all)).trans e.div.map_zero⟩
  exact ⟨δ, fun m => ⟨fun X => e.bdl_iff.2 trivial, fun s => (e.ht_eq trivial).trans (congrArg (-·) (𝒜.atlasDegree_zero_chart_of_sat τ m s)), fun p Δ s t h => by
    rw [← 𝒜.distAt_eq τ m s t p h, ← e.distAt_eq, map_smul]; rfl⟩⟩

theorem exists_structure_realizing_tensor_products [HasCompletions] : ∃ (L : Lin) (_ : World L) (δ : PrimeDivisors L P) (c : Site → ∀ {W : C}, Spectator W → Chart L W),
    ∀ s {W : C} (h : Spectator W), Realizes τ δ (c s h) ∧ (∀ {ι : Type} [Finite ι] (X : SumSubobject W ι), On {s} (c s h X) ∧ ∀ g, perm g (c s h X) = c (g s) h X) ∧
      ∀ t ≠ s, ∀ {W' : C} (k : Spectator W'), ∃ d, Realizes τ δ d ∧ IsProd (c s h) (c t k) d := by
  obtain ⟨L, _, ⟨K⟩⟩ := exists_colimit (U := factor C) (·.2.2)
  let _ := K.tensor; let _ := K.atlas.degrees τ; have := K.invariant τ; have := K.incompleteModel_tensor τ
  obtain ⟨L', _, ⟨e⟩⟩ := HasCompletions.out L
  let ch {W : C} (c : Chart L W) : Chart L' W := c.comp e.toEmb
  obtain ⟨δ, real⟩ := K.atlas.exists_realizes τ e
  refine ⟨L', _, δ, fun s _ h => ch (K.chart s h), fun s W h => ⟨real (K.chart_mem s h), fun X => ?_, fun t n W' k => ?_⟩⟩
  · have p g : perm g (ch (K.chart s h) X) = ch (K.chart (g s) h) X :=
      (e.map_perm ..).symm.trans (congrArg (e ·) ((K.move_apply ..).trans (congrArg _ (push_id _))))
    exact ⟨⟨_, subset_rfl, Set.countable_singleton s, fun g f => by rw [p, f s rfl]⟩, p⟩
  · obtain ⟨d, m, p⟩ := K.exists_prod (l := [(s, ⟨W, h⟩)]) (m := [(t, ⟨W', k⟩)]) (by simp) (by simp) (by simp [n.symm]) (ρ_ W).inv (ρ_ W').inv
    exact ⟨_, real m, fun X Y => Eq.trans (by simp [tens, ch, Chart.comp, Colimit.chart]) (congrArg (e ·) (p X Y))⟩

variable {Z : Flow} {π : Primes Z} {τ : Twists C π.P} {A : Z → Subobject W}

theorem Realizes.exists_code [World L] {δ : PrimeDivisors L π.P} {φ : Chart L W} (r : Realizes τ δ φ) (h : IsCode π τ A) : ∃ c : Code L π,
    Realizes τ c.toPrimeDivisors φ ∧ (∀ z, c.A z = φ (auxiliaryTransform (A z))) ∧ (IsLipschitz π τ A → c.Lipschitz) ∧ (IsFaithful A → c.Faithful) := by
  have s z := (isQuot_ofSubobject_cokernel _).bundle_iff.1 (h.subbundle z)
  have inj {z z'} (e : φ (auxiliaryTransform (A z)) = φ (auxiliaryTransform (A z'))) : A z = A z' :=
    auxiliaryTransform.injective ((φ.le_of_sat (s z') le_top e.le).antisymm (φ.le_of_sat (s z) le_top e.ge))
  have d {a : ℝ} (pos : 0 < a) p z z' :=
    (r.distAt_eq p (s z') (s z) (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))).trans (distance_eq_gap ..).symm
  refine ⟨⟨δ, fun z => φ (auxiliaryTransform (A z)), fun _ => r.bdl _, Metric.uniformContinuous_iff.2 ?_, ?_, fun ε p => ?_, ?_⟩, r, fun _ => rfl,
    .imp fun _ k a p => by simpa only [d p] using k a p, fun k u p e => k u p fun z => inj (e z)⟩
  · simp only [dist_eq_rk, ← φ.map_sup, ← φ.map_inf, φ.rk_eq, ← (auxiliaryTransform (W := W)).map_sup, ← (auxiliaryTransform (W := W)).map_inf, size_ofSubobject]; exact h.continuous
  · simp only [r.ht_eq (s _), size_ofSubobject]; exact h.height_le
  · exact (h.congruent ε p).imp fun a k => by simpa only [d k.1] using k
  · exact h.exists_ne.imp fun _ => .imp fun _ => mt inj

theorem exists_code [HasCompletions] (h : IsCode π τ A) : ∃ (L : Lin) (_ : World L) (c : Code L π) (φ : Chart L W),
    Realizes τ c.toPrimeDivisors φ ∧ (∀ z, c.A z = φ (auxiliaryTransform (A z))) ∧ (IsLipschitz π τ A → c.Lipschitz) ∧ (IsFaithful A → c.Faithful) := by
  obtain ⟨L, _, δ, φ, k⟩ := exists_structure_realizing_tensor_products τ
  obtain ⟨c, k⟩ := (k (0 : ℝ) ⟨h.constant, h.rank_one⟩).1.exists_code h
  exact ⟨L, _, c, _, k⟩

theorem exists_ne_of_height {c : ℝ} (p : 0 < c) (h : ∀ z, c * Z.exp z ≤ height (A z)) : ∃ z z', A z ≠ A z' := by
  obtain ⟨t, k⟩ := ((Real.tendsto_exp_atTop.const_mul_atTop p).eventually_gt_atTop (height (A 1))).exists
  exact ⟨Z.real t, 1, fun e => k.not_ge (by simpa [e] using h (Z.real t))⟩

end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/Constants.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι : Type} [Finite ι] {A Q W : C} {L : Lin} (τ : Twists C P)

theorem exists_embedding {U : C} (h : IsConstant U) :
    ∃ (S W : C) (n : ℕ) (f : Fin n → (S ⊗ U ⟶ W)), Spectator S ∧ Spectator W ∧ Injective (ev f) := by
  obtain ⟨n, l⟩ := exists_nat_gt (rank U)
  have p := (Rules.rank_nonneg U).trans_lt l
  obtain ⟨Q, q, rQ⟩ := Rules.exists_constant (C := C) (inv_nonneg.2 p.le)
  obtain ⟨R, r, rR⟩ := Rules.exists_constant (C := C) (sub_nonneg.2 ((div_le_one p).2 l.le))
  have s := spectator_sum (ι := Fin n) q (by simp [rQ, p.ne'])
  rw [constant_iff] at h q r
  have := Rules.left_exact h.1
  let j : U ⊗ Q ⟶ (U ⊗ Q) ⊞ R := biprod.inl
  have a := isQuot_im (ev_unit_inj j)
  have b : IsQuot (im fun _ : Unit => j) ⊤ R := ⟨le_top, _, _, biprod.snd, ev_unit_inj (𝟙 _), im_epi _, inferInstance, fun x =>
    (elements_exact_of_exact (ShortComplex.Splitting.ofHasBinaryBiproduct (U ⊗ Q) R).exact x).trans (by simp [mem_im, funext_iff, j])⟩
  have e χ [Adds χ] : χ ((U ⊗ Q) ⊞ R) = χ (U ⊗ Q) + χ R := by rw [a.size χ, b.size χ, (isQuot_top _).size χ]; ring
  have w : Spectator ((U ⊗ Q) ⊞ R) := by
    refine ⟨constant_iff.2 ⟨(isQuot_top _).bundle_iff.2 ((a.bundle_iff.1 (Rules.bundle_tensor h.1 q.1)).trans (b.bundle_iff.1 r.1)),
      by simp [e, Rules.degree_tensor _ h.1, h, q, r], (isQuot_top _).near_iff.2 fun Z _ _ => ?_⟩, by simp [e, Rules.rank_tensor _ h.1, rQ, rR, div_eq_mul_inv]⟩
    linarith [a.near_iff.1 (h.2.2.tensor h.1 q.1 q.2.2) (Z ⊓ _) bot_le inf_le_right, b.near_iff.1 r.2.2 (Z ⊔ _) le_sup_right le_top,
      size_modular degree Z (im fun _ => j)]
  have i : Injective (ev fun i => U ◁ biproduct.π (fun _ : Fin n => Q) i ≫ j) := fun x y e =>
    ev_map_inj (tensorLeft U) ev_biproduct.1 (funext fun i => el_injective₂ j (by simpa using congrFun e i))
  exact ⟨_, _, n, _, s, w, ev_comp_inj (β_ _ U).hom i⟩

def along (f : ι → (A ⟶ W)) (Y : SumSubobject A Unit) : SumSubobject W ι := ⟨Y.group.map ((ev f).comp (Pi.evalAddMonoidHom _ ())), by
  obtain ⟨_, B, g, rfl⟩ := Y
  exact ⟨B, fun i => g () ≫ f i, by rw [AddMonoidHom.map_range]; congr 1; ext; simp⟩⟩

variable {f : ι → (A ⟶ W)} {X Y : SumSubobject A Unit}

theorem mem_along {x} : x ∈ along f Y ↔ ∃ y ∈ Y, ev f (y ()) = x := .rfl
theorem along_im (g : Q ⟶ A) : along f (im fun _ => g) = im fun i => g ≫ f i := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_along, mem_im]

theorem along_sup : along f (X ⊔ Y) = along f X ⊔ along f Y := Lin.Sub.ext fun x => SetLike.ext_iff.1 (AddSubgroup.map_sup X.group Y.group _) x

theorem along_inf (i : Injective (ev f)) : along f (X ⊓ Y) = along f X ⊓ along f Y :=
  Lin.Sub.ext fun x => SetLike.ext_iff.1 (AddSubgroup.map_inf X.group Y.group ((ev f).comp (Pi.evalAddMonoidHom _ ())) fun _ _ h => funext fun _ => i h) x

theorem along_act (I : UnitSubobject C) : along f (act I Y) = act I (along f Y) := by
  obtain ⟨⟨_, _, rfl⟩, _, _, rfl⟩ := And.intro (exists_im_unit Y) (exists_im_unit I); simp [im_act, along_im]

theorem IsQuot.along (h : IsQuot X Y Q) (i : Injective (ev f)) : IsQuot (along f X) (along f Y) Q := by
  obtain ⟨l, B, g, q, hg, rfl, s, hq⟩ := h
  refine ⟨fun _ => .imp fun _ => .imp_left (@l _), B, _, q, fun a b e => hg (funext fun _ => i (by simpa using e)), (along_im (g ())).symm, s, fun a => ?_⟩
  rw [hq, ev_comp]; exact ⟨fun m => ⟨_, m, rfl⟩, fun ⟨y, m, e⟩ => (show y = ev g a from funext fun _ => i e) ▸ m⟩

structure Embeds [World L] (δ : PrimeDivisors L P) {U : C} (φ : Subobject U → L.Sub ι) : Prop where
  map_sup (Y Y' : Subobject U) : φ (Y ⊔ Y') = φ Y ⊔ φ Y'
  map_inf (Y Y' : Subobject U) : φ (Y ⊓ Y') = φ Y ⊓ φ Y'
  rk_eq (Y : Subobject U) : rk (φ Y) = rank (Y : C)
  bdl (Y : Subobject U) : Bdl (φ Y)
  ht_eq {Y : Subobject U} : IsSubbundle Y → ht (φ Y) = height Y
  distAt_eq {Y Y' : Subobject U} (p : P) {Δ : ℝ} : IsSubbundle Y → IsSubbundle Y' → 0 < Δ →
    distAt (Δ • δ.div p) (φ Y) (φ Y') = τ.distance p Δ Y Y'

variable {τ} [World L] {δ : PrimeDivisors L P} {U : C}

theorem Embeds.dist_eq {φ : Subobject U → L.Sub ι} (h : Embeds τ δ φ) (Y Y') : dist (φ Y) (φ Y') = distance Y Y' := by
  rw [dist_eq_rk, ← h.map_sup, ← h.map_inf, h.rk_eq, h.rk_eq, distance]

theorem exists_embeds (all : ∀ {W : C}, Spectator W → ∃ c : Chart L W, Realizes τ δ c) (h : IsConstant U) :
    ∃ (n : ℕ) (φ : Subobject U → L.Sub (Fin n)), Embeds τ δ φ := by
  obtain ⟨S, W, n, f, s, w, i⟩ := exists_embedding h
  obtain ⟨c, r⟩ := all w
  let j (Y : SumSubobject U Unit) := along f (up S Y)
  have sup X Y : j (X ⊔ Y) = j X ⊔ j Y := (congrArg _ (times_sup ..)).trans along_sup
  have inf X Y : j (X ⊓ Y) = j X ⊓ j Y := (congrArg _ ((upHom s h.1).map_inf X Y)).trans (along_inf i)
  have e χ [Adds χ] Y : size χ (j Y) = size χ (up S Y) := by
    obtain ⟨B, g, k, e⟩ := exists_im (up S Y)
    simp only [j, ← e]; rw [along_im (g ()), size_im χ k, size_im χ fun a b e => k (funext fun _ => i (by simpa using e))]
  have d Y := (e degree Y).trans (degree_up₂ s h.1 Y)
  have top : Sat (j ⊤) ⊤ := ⟨le_top, fun Z _ _ _ => (dgr_nonpos_of_isConstant w.const Z).trans (by simp [d, (constant_iff.1 h).2.1])⟩
  have sat {Y : Subobject U} (b : IsSubbundle Y) : Sat (j (auxiliaryTransform Y)) ⊤ :=
    .trans ((((isQuot_top S).times s.bundle h.1 (isQuot_ofSubobject_cokernel Y)).along i).bundle_iff.1 (Rules.bundle_tensor s.bundle b)) top
  refine ⟨n, fun Y => c (j (auxiliaryTransform Y)), by simp [(auxiliaryTransform (W := U)).map_sup, sup], by simp [(auxiliaryTransform (W := U)).map_inf, inf], by simp [e, subobjectRank_up s h.1],
    fun _ => r.bdl _, fun b => by rw [r.ht_eq (sat b), d, size_ofSubobject, GaussianFoundations.Statement.height], fun p Δ a b pos => ?_⟩
  rw [r.distAt_eq p (sat a) (sat b) pos, distance_eq_gap, ← ideal_prime τ p pos]
  have v : 0 ≤ Δ • prime p := fun q => mul_nonneg pos.le (Finsupp.single_nonneg.2 zero_le_one q)
  have t : j (act (ideal τ (Δ • prime p)) ⊤) = j ⊤ ⊓ act (ideal τ (Δ • prime p)) ⊤ := by
    refine ((congrArg _ (times_act ..)).trans (along_act _)).trans (le_antisymm (le_inf (act_le ..) (act_mono le_rfl le_top)) ?_)
    exact c.le_of_sat (top.act w.bundle _) inf_le_right ((c.mono inf_le_left).trans (c.map_act τ v).ge)
  generalize ideal τ (Δ • prime p) = I at t
  have k Y : (Bridge.size Statement.Numbers.degree) (j Y ⊔ act I ⊤) = (Bridge.size Statement.Numbers.degree) (Y ⊔ act I ⊤) + (Bridge.size Statement.Numbers.degree) (act I ⊤ : SumSubobject W (Fin n)) - (Bridge.size Statement.Numbers.degree) (act I ⊤ : SumSubobject U Unit) := by
    have := d (Y ⊓ act I ⊤)
    rw [inf, t, ← inf_assoc, ← inf, inf_top_eq] at this
    linarith [size_modular degree (j Y) (act I ⊤), size_modular degree Y (act I ⊤), d Y]
  simp only [gap_eq, ← sup, k]; ring

end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/CategoryOfStructure/SymmetricFamilies.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open Lin.Sub Sheaf Function Equiv
open Shape (Map shift)
variable {L : Lin} [World L] [Sheaves L] {s t u : Shape} {T T' : Grade} {g : Perm Site} {ι κ : Type} [Finite ι] [Finite κ]

variable (L) in
structure Fam (s : Shape) where
  fib (T : Grade) : L.Sheaf (s.Fib T)
  le_move {g : Perm Site} {T T' : Grade} (h : T.1.map (g • ·) = T'.1) : fib T' ≤ (move g (fib T)).reindex (shift h)

variable (L) in
abbrev Vec (s : Shape) := ∀ T, s.Fib T → (Core.lin L).M

def pull (p : Map s t) : Vec L t →+ Vec L s := ⟨⟨fun x T i => x T (p.fib T i), rfl⟩, fun _ _ => rfl⟩

def join (x : Vec L s) (y : Vec L t) : Vec L (s.sum t) := fun T i =>
  i.1.rec (motive := fun i => (s.sum t).supp i = T.1 → _) (fun i h => x T ⟨i, h⟩) (fun i h => y T ⟨i, h⟩) i.2

@[simp] theorem pull_id (x : Vec L s) : pull .id x = x := rfl
@[simp] theorem pull_comp (q : Map t u) (p : Map s t) (x : Vec L u) : pull (q.comp p) x = pull p (pull q x) := rfl
@[simp] theorem pull_inl (x : Vec L s) (y : Vec L t) : pull .inl (join x y) = x := rfl
@[simp] theorem pull_inr (x : Vec L s) (y : Vec L t) : pull .inr (join x y) = y := rfl
@[simp] theorem join_pull (x : Vec L (s.sum t)) : join (pull .inl x) (pull .inr x) = x := by ext T ⟨_ | _, _⟩ <;> rfl
@[simp] theorem join_zero : join (0 : Vec L s) (0 : Vec L t) = 0 := join_pull 0

namespace Fam
variable {X Y : Fam L s} {x : Vec L s}

theorem fib_move (X : Fam L s) (h : T.1.map (g • ·) = T'.1) : X.fib T' = (move g (X.fib T)).reindex (shift h) := by
  have k : T'.1.map (g⁻¹ • ·) = T.1 := by simp [← h]
  refine (X.le_move h).antisymm ((reindex_mono ((move g).mono (X.le_move k))).trans ?_)
  rw [Lax.map_reindex, move_move_inv, reindex_reindex, show (shift k).trans (shift h) = .refl (s.Fib T') from
    Equiv.ext fun i => Subtype.ext (s.move_inv (g := g⁻¹) i), reindex_refl]

theorem lies (X : Fam L s) (T : Grade) : Lies (sites T.1) (X.fib T) := by
  refine (lies_iff ((T.1.finite_toSet.countable.biUnion fun b _ => Set.countable_range b).mono fun x h => by simpa [sites] using h)).2 fun g e => ?_
  have h : T.1.map (g • ·) = T.1.map id := Multiset.map_congr rfl fun b m => Embedding.ext fun n => e _ ⟨b, m, n, rfl⟩
  rw [Multiset.map_id] at h
  have := X.fib_move h
  rwa [show shift h = .refl (s.Fib T) from Equiv.ext fun i => Subtype.ext (s.move_fixed i (by rwa [i.2])), reindex_refl, eq_comm] at this

theorem fib_le (h : ∀ x : Vec L s, (∀ T, x T ∈ X.fib T) → ∀ T, x T ∈ Y.fib T) (T) : X.fib T ≤ Y.fib T := fun x m => by
  classical
  simpa using h (Pi.single T x) (fun T' => by obtain rfl | e := eq_or_ne T' T <;> simp [*]) T

instance : SetLike (Fam L s) (Vec L s) where
  coe X := {x | ∀ T, x T ∈ X.fib T}
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h => by congr; exact funext fun T => (fib_le h.le T).antisymm (fib_le h.ge T)

instance : PartialOrder (Fam L s) := .ofSetLike (Fam L s)

instance : AddSubgroupClass (Fam L s) (Vec L s) :=
  { add_mem {X} _ _ h k T := add_mem (s := X.fib T) (h T) (k T)
    zero_mem X T := zero_mem (X.fib T)
    neg_mem {X} _ h T := neg_mem (s := X.fib T) (h T) }

theorem mem_iff : x ∈ X ↔ ∀ T, x T ∈ X.fib T := .rfl
theorem le_iff : X ≤ Y ↔ ∀ T, X.fib T ≤ Y.fib T := ⟨fib_le, fun h _ m T => h T (m T)⟩
theorem ext_fib (h : ∀ T, X.fib T = Y.fib T) : X = Y := SetLike.ext (by simp [mem_iff, h])

instance : Lattice (Fam L s) where
  inf X Y := ⟨X.fib ⊓ Y.fib, fun h => by rw [Pi.inf_apply, Pi.inf_apply, Hom.map_inf, reindex_inf]; exact inf_le_inf (X.le_move h) (Y.le_move h)⟩
  sup X Y := ⟨X.fib ⊔ Y.fib, fun h => by rw [Pi.sup_apply, Pi.sup_apply, Hom.map_sup, reindex_sup]; exact sup_le_sup (X.le_move h) (Y.le_move h)⟩
  inf_le_left _ _ := le_iff.2 fun _ => inf_le_left
  inf_le_right _ _ := le_iff.2 fun _ => inf_le_right
  le_inf _ _ _ h k _ m T := ⟨h m T, k m T⟩
  le_sup_left _ _ := le_iff.2 fun _ => le_sup_left
  le_sup_right _ _ := le_iff.2 fun _ => le_sup_right
  sup_le _ _ _ h k := le_iff.2 fun T => sup_le (le_iff.1 h T) (le_iff.1 k T)

instance : BoundedOrder (Fam L s) where
  top := ⟨⊤, by simp⟩
  bot := ⟨⊥, by simp⟩
  le_top _ _ _ _ := trivial
  bot_le _ := le_iff.2 fun _ => bot_le

def map (p : Map s t) (X : Fam L t) : Fam L s := ⟨fun T => (X.fib T).map (.pull (p.fib T)), fun h => by
  rintro _ ⟨x, m, rfl⟩
  rw [Hom.map_map, mem_reindex]; exact ⟨_, mem_reindex.1 (X.le_move h m), by simp⟩⟩

def comap (p : Map s t) (X : Fam L s) : Fam L t := ⟨fun T => (X.fib T).comap (.pull (p.fib T)), fun h x m => by simpa using X.le_move h m⟩

@[simp] theorem fib_inf : (X ⊓ Y).fib T = X.fib T ⊓ Y.fib T := rfl
@[simp] theorem fib_sup : (X ⊔ Y).fib T = X.fib T ⊔ Y.fib T := rfl
@[simp] theorem fib_top : (⊤ : Fam L s).fib T = ⊤ := rfl
@[simp] theorem fib_bot : (⊥ : Fam L s).fib T = ⊥ := rfl
theorem fib_map {p : Map t s} : (X.map p).fib T = (X.fib T).map (.pull (p.fib T)) := rfl
theorem fib_comap {p : Map s t} : (X.comap p).fib T = (X.fib T).comap (.pull (p.fib T)) := rfl

@[simp] theorem mem_inf : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := forall_and
@[simp] theorem mem_top : x ∈ (⊤ : Fam L s) := fun _ => trivial
@[simp] theorem mem_bot : x ∈ (⊥ : Fam L s) ↔ x = 0 := funext_iff.symm
@[simp] theorem mem_comap {p : Map s t} {y} : y ∈ X.comap p ↔ pull p y ∈ X := by simp [mem_iff, comap, pull]

theorem mem_map {p : Map t s} {y} : y ∈ X.map p ↔ ∃ x ∈ X, pull p x = y := by
  simp only [mem_iff, fib_map, Lin.Sub.mem_map, Classical.skolem, forall_and, Mat.pull_app]
  exact exists_congr fun _ => .and .rfl funext_iff.symm

theorem mem_sup : x ∈ X ⊔ Y ↔ ∃ y ∈ X, x - y ∈ Y := by simp only [mem_iff, fib_sup, mem_sup_iff_sub, Classical.skolem, forall_and]; rfl

theorem gc (p : Map s t) : GaloisConnection (map (L := L) p) (comap p) := fun _ _ => by simp only [le_iff]; exact forall_congr' fun _ => map_le_iff
theorem pull_mem (p : Map t s) (h : x ∈ X) : pull p x ∈ X.map p := mem_map.2 ⟨x, h, rfl⟩
@[simp] theorem map_id : X.map .id = X := SetLike.ext (by simp [mem_map])

theorem fib_eq_bot (X : Fam L s) (h : s.bound ≤ T.card) : X.fib T = ⊥ := le_bot_iff.1 fun _ _ => funext (s.isEmpty h).elim

end Fam

structure Number (L : Lin) [World L] [Sheaves L] where
  of {ι : Type} [Finite ι] : L.Sheaf ι → ℝ
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : of (F ⊓ ker f) + of (F.map f) = of F
  move {ι κ : Type} [Finite ι] [Finite κ] (g : Perm Site) (e : ι ≃ κ) (F : L.Sheaf ι) : of ((move g F).reindex e) = of F

def rnk : Number L := ⟨fun F => rk (sat F), by simp [rk_exact], by simp⟩
def hgt : Number L := ⟨height, height_exact, by simp⟩

@[simp] theorem rank_of_eq_rk_sat (F : L.Sheaf ι) : rnk.of F = rk (sat F) := rfl
@[simp] theorem of_eq_height (F : L.Sheaf ι) : hgt.of F = height F := rfl

namespace Number
variable (χ : Number L) {X Y : Fam L s}

def size (X : Fam L s) : ℝ := total fun T => χ.of (X.fib T)

@[simp] theorem of_bot : χ.of (⊥ : L.Sheaf ι) = 0 := by simpa using χ.exact (1 : Mat ι ι) ⊥

theorem of_grade (X : Fam L s) (T : Grade) : χ.of (X.fib (grade T.card)) = χ.of (X.fib T) :=
  (Grade.exists_move (card_grade T.card)).elim fun g h => by rw [X.fib_move h, χ.move]

theorem size_eq (X : Fam L s) {N} (h : s.bound ≤ N) : χ.size X = ∑ n ∈ .range N, weight n * χ.of (X.fib (grade n)) :=
  total_eq fun T l => by rw [X.fib_eq_bot (h.trans l), of_bot]

theorem size_sub (X Y : Fam L s) : χ.size X - χ.size Y = total fun T => χ.of (X.fib T) - χ.of (Y.fib T) := by
  rw [total_eq (N := s.bound) fun T l => by simp [Fam.fib_eq_bot _ l], χ.size_eq X le_rfl, χ.size_eq Y le_rfl]; simp [NNReal.smul_def, mul_sub]

@[simp] theorem size_bot : χ.size (⊥ : Fam L s) = 0 := by simp [size, total]

theorem size_exact (p : Map t s) (X : Fam L s) : χ.size (X ⊓ .comap p ⊥) + χ.size (X.map p) = χ.size X := by
  simp only [χ.size_eq _ (le_max_left s.bound t.bound), χ.size_eq _ (le_max_right s.bound t.bound), ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (χ.exact ..)

theorem size_mono (h : ∀ T, χ.of (X.fib T) ≤ χ.of (Y.fib T)) : χ.size X ≤ χ.size Y := by
  rw [χ.size_eq X le_rfl, χ.size_eq Y le_rfl]; gcongr; exact h _

theorem le_of_size_le (h : ∀ T, χ.of (X.fib T) ≤ χ.of (Y.fib T)) (k : χ.size Y ≤ χ.size X) (T) : χ.of (Y.fib T) ≤ χ.of (X.fib T) := by
  obtain l | l := le_or_gt s.bound T.card
  · simp [Fam.fib_eq_bot _ l]
  contrapose! k
  rw [χ.size_eq X le_rfl, χ.size_eq Y le_rfl]
  refine Finset.sum_lt_sum (fun _ _ => by gcongr; exact h _) ⟨_, Finset.mem_range.2 l, ?_⟩
  rw [of_grade, of_grade]; exact mul_lt_mul_of_pos_left k (by unfold weight; positivity)

end Number

def Def (P : Vec L s → Prop) : Prop := ∃ X : Fam L s, ∀ x, x ∈ X ↔ P x

def Def₂ (r : Vec L s → Vec L t → Prop) : Prop := Def (s := s.sum t) fun z => r (pull .inl z) (pull .inr z)

variable {P Q : Vec L s → Prop} {r : Vec L s → Vec L t → Prop}

theorem Fam.def (X : Fam L s) : Def (· ∈ X) := ⟨X, fun _ => .rfl⟩
theorem Def.and : Def P → Def Q → Def fun x => P x ∧ Q x := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊓ Y, by simp [h, k]⟩
theorem Def.app (h : Def P) (p : Map s t) : Def fun x => P (pull p x) := h.elim fun X h => ⟨X.comap p, by simp [h]⟩

theorem Def.sub (h : Def P) (p q : Map s t) : Def fun x => P (pull p x - pull q x) := h.elim fun X e =>
  ⟨⟨fun T => (X.fib T).comap (.pull (p.fib T) - .pull (q.fib T)), fun h x m => by simpa [Pi.sub_def] using X.le_move h m⟩, by simp [← e, Fam.mem_iff, pull]⟩

namespace Def₂

theorem app (h : Def₂ r) (p : Map s u) (q : Map t u) : Def fun x => r (pull p x) (pull q x) := Def.app h (p.elim q)
theorem flip (h : Def₂ r) : Def₂ fun y x => r x y := h.app .inr .inl

theorem dom : Def₂ r → Def fun x => ∃ y, r x y := fun ⟨X, h⟩ => ⟨X.map .inl, fun x => Fam.mem_map.trans
  ⟨fun ⟨z, m, e⟩ => e ▸ ⟨_, (h z).1 m⟩, fun ⟨y, m⟩ => ⟨join x y, (h _).2 m, rfl⟩⟩⟩

theorem comp {r' : Vec L t → Vec L u → Prop} (h : Def₂ r) (k : Def₂ r') : Def₂ fun x z => ∃ y, r x y ∧ r' y z :=
  dom (s := s.sum u) (r := fun w y => r (pull .inl w) y ∧ r' y (pull .inr w)) ((h.app (.comp .inl .inl) .inr).and (k.app .inr (.comp .inl .inr)))

theorem zero : Def₂ r → r 0 0 := fun ⟨X, h⟩ => (h 0).1 (zero_mem X)

theorem sub {x y x' y'} : Def₂ r → r x y → r x' y' → r (x - x') (y - y') := fun ⟨_, h⟩ a b =>
  (h _).1 (sub_mem ((h (join x y)).2 a) ((h (join x' y')).2 b))

theorem add {x y x' y'} (h : Def₂ r) (a : r x y) (b : r x' y') : r (x + x') (y + y') := by simpa using h.sub a (h.sub h.zero b)

end Def₂

theorem def_pull (p : Map t s) : Def₂ fun x y : Vec L _ => pull p x = y := by
  simpa [Def₂, sub_eq_zero] using (⊥ : Fam L t).def.sub (.comp .inl p) (.inr (s := s))

end GaussianFoundations.Converse
end
end

-- CategoriesAndStructures/CategoryOfStructure/Abelian.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits
open Shape (Map)
variable {L : Lin} [World L] [Sheaves L] {s t : Shape}

variable (L) in
structure Obj : Type where
  shape : Shape
  bot : Fam L shape
  top : Fam L shape
  le : bot ≤ top

structure Arrow (E F : Obj L) where
  rel : Vec L E.shape → Vec L F.shape → Prop
  defn : Def₂ rel
  total {x} : x ∈ E.top → ∃ y, rel x y
  mem {x y} : rel x y → x ∈ E.top ∧ y ∈ F.top
  null {x y} : x ∈ E.bot → (rel x y ↔ y ∈ F.bot)

variable {E F G : Obj L}

theorem Arrow.congr (f : Arrow E F) {x y x' y'} (h : f.rel x y) (a : x - x' ∈ E.bot) : f.rel x' y' ↔ y - y' ∈ F.bot := by
  rw [← f.null a]; exact ⟨f.defn.sub h, fun k => by simpa using f.defn.sub h k⟩

theorem Arrow.ext {f g : Arrow E F} (h : ∀ x ∈ E.top, ∃ y, f.rel x y ∧ g.rel x y) : f = g := by
  suffices f.rel = g.rel by cases f; cases g; congr
  ext x y
  by_cases m : x ∈ E.top
  · obtain ⟨z, a, b⟩ := h x m; rw [f.congr a (by simp), g.congr b (by simp)]
  · exact iff_of_false (m ∘ And.left ∘ f.mem) (m ∘ And.left ∘ g.mem)

theorem exists_arrow {r} (d : Def₂ r) (total : ∀ x ∈ E.top, ∃ y ∈ F.top, r x y) (null : ∀ x ∈ E.bot, ∀ y, r x y → y ∈ F.bot) :
    ∃ f : Arrow E F, ∀ x ∈ E.top, ∀ y, r x y → f.rel x y := by
  refine ⟨⟨fun x y => x ∈ E.top ∧ ∃ v, r x v ∧ v - y ∈ F.bot, (E.top.def.app .inl).and (d.comp (r' := (· - · ∈ F.bot)) (F.bot.def.sub .inl .inr)),
    fun m => (total _ m).imp fun y h => ⟨m, y, h.2, by simp⟩, fun ⟨m, v, h, k⟩ => ⟨m, ?_⟩, fun m => ⟨fun ⟨_, v, h, k⟩ => ?_, fun k => ?_⟩⟩,
    fun x m y h => ⟨m, y, h, by simp⟩⟩
  · obtain ⟨u, a, b⟩ := total _ m
    simpa using sub_mem a (F.le (add_mem (null _ (by simp) _ (d.sub b h)) k))
  · simpa using sub_mem (null _ m _ h) k
  · exact ⟨E.le m, (total _ (E.le m)).imp fun v h => ⟨h.2, sub_mem (null _ m _ h.2) k⟩⟩

def Arrow.Selects (f : Arrow E F) (p : Map F.shape E.shape) : Prop := ∀ x ∈ E.top, f.rel x (pull p x)

theorem exists_select (p : Map F.shape E.shape) (h : E.top.map p ≤ F.top) (k : E.bot.map p ≤ F.bot) : ∃ f : Arrow E F, f.Selects p :=
  (exists_arrow (def_pull p) (fun _ m => ⟨_, h (Fam.pull_mem p m), rfl⟩) fun _ m _ e => e ▸ k (Fam.pull_mem p m)).imp fun _ h x m => h x m _ rfl

def Arrow.id (E : Obj L) : Arrow E E := (exists_select .id Fam.map_id.le Fam.map_id.le).choose

theorem Arrow.id_rel {x} (m : x ∈ E.top) : (id E).rel x x := (exists_select .id Fam.map_id.le Fam.map_id.le).choose_spec x m

theorem Arrow.eq_of_le {f g : Arrow E F} (h : ∀ x y, g.rel x y → f.rel x y) : f = g := ext fun x m => (g.total m).imp fun y k => ⟨h x y k, k⟩

instance : SmallCategory (Obj L) where
  Hom := Arrow
  id := .id
  comp f g := ⟨_, f.defn.comp g.defn, fun m => (f.total m).elim fun y h => (g.total (f.mem h).2).imp fun _ k => ⟨y, h, k⟩,
    fun ⟨_, h, k⟩ => ⟨(f.mem h).1, (g.mem k).2⟩,
    fun m => ⟨fun ⟨_, h, k⟩ => (g.null ((f.null m).1 h)).1 k, fun k => ⟨0, (f.null m).2 (zero_mem _), (g.null (zero_mem _)).2 k⟩⟩⟩
  id_comp f := Arrow.eq_of_le fun x _ h => ⟨x, Arrow.id_rel (f.mem h).1, h⟩
  comp_id f := Arrow.eq_of_le fun _ y h => ⟨y, h, Arrow.id_rel (f.mem h).2⟩
  assoc _ _ _ := Arrow.eq_of_le fun _ _ ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩

def select (p : Map F.shape E.shape) (h : E.top.map p ≤ F.top) (k : E.bot.map p ≤ F.bot) : E ⟶ F := (exists_select p h k).choose

theorem selects (p : Map F.shape E.shape) (h k) : (select p h k).Selects p := (exists_select p h k).choose_spec

theorem exists_sub (f g : E ⟶ F) : ∃ h : E ⟶ F, ∀ x y y', f.rel x y → g.rel x y' → h.rel x (y - y') := by
  have d : Def₂ fun x y => ∃ u, f.rel x u ∧ ∃ w ∈ E.bot, g.rel (x - w) (u - y) :=
    Def₂.dom (s := .sum _ _) (r := fun z u => f.rel (pull .inl z) u ∧ ∃ w ∈ E.bot, g.rel (pull .inl z - w) (u - pull .inr z)) <|
      (f.defn.app (.comp .inl .inl) .inr).and <| Def₂.dom <| (E.bot.def.app .inr).and <|
        Def.sub g.defn (.comp .inl (.elim (.comp .inl .inl) .inr)) (.elim .inr (.comp .inl (.comp .inl .inr)))
  refine (exists_arrow d (fun x m => ?_) fun x m y ⟨u, a, w, k, b⟩ => ?_).imp fun _ h x y y' a b => h x (f.mem a).1 _ ⟨y, a, 0, by simpa⟩
  · obtain ⟨⟨y, a⟩, y', b⟩ := And.intro (f.total m) (g.total m)
    exact ⟨_, sub_mem (f.mem a).2 (g.mem b).2, y, a, 0, by simpa⟩
  · simpa using sub_mem ((f.null m).1 a) ((g.null (sub_mem m k)).1 b)

instance : Zero (E ⟶ F) := ⟨fun x y => x ∈ E.top ∧ y ∈ F.bot, (E.top.def.app .inl).and (F.bot.def.app .inr), fun m => ⟨0, m, zero_mem _⟩,
  fun h => ⟨h.1, F.le h.2⟩, fun m => and_iff_right (E.le m)⟩
instance : Neg (E ⟶ F) := ⟨fun f => (exists_sub 0 f).choose⟩
instance : Add (E ⟶ F) := ⟨fun f g => (exists_sub f (-g)).choose⟩

variable {f g : E ⟶ F} {x : Vec L E.shape} {y y' : Vec L F.shape}

theorem zero_rel (m : x ∈ E.top) : (0 : E ⟶ F).rel x 0 := ⟨m, zero_mem _⟩
theorem neg_rel (h : f.rel x y) : (-f).rel x (-y) := zero_sub y ▸ (exists_sub 0 f).choose_spec _ _ _ (zero_rel (f.mem h).1) h
theorem add_rel (h : f.rel x y) (k : g.rel x y') : (f + g).rel x (y + y') := sub_neg_eq_add y y' ▸ (exists_sub f (-g)).choose_spec _ _ _ h (neg_rel k)

instance : AddGroup (E ⟶ F) := .ofLeftAxioms
  (fun f g h => Arrow.ext fun _ m => let ⟨x, a⟩ := f.total m; let ⟨y, b⟩ := g.total m; let ⟨z, c⟩ := h.total m
    ⟨_, add_rel (add_rel a b) c, add_assoc x y z ▸ add_rel a (add_rel b c)⟩)
  (fun f => Arrow.eq_of_le fun _ _ a => by simpa using add_rel (zero_rel (f.mem a).1) a)
  fun f => Arrow.ext fun _ m => (f.total m).elim fun _ a => ⟨0, by simpa using add_rel (neg_rel a) a, zero_rel m⟩

instance : Preadditive (Obj L) :=
  { homGroup _ _ := ⟨fun f g => Arrow.ext fun _ m => let ⟨x, a⟩ := f.total m; let ⟨y, b⟩ := g.total m; ⟨_, add_rel a b, add_comm x y ▸ add_rel b a⟩⟩, add_comp _ _ _ f g h := Arrow.ext fun _ m => let ⟨_, _, a, a'⟩ := (f ≫ h).total m; let ⟨_, _, b, b'⟩ := (g ≫ h).total m
      ⟨_, ⟨_, add_rel a b, h.defn.add a' b'⟩, add_rel ⟨_, a, a'⟩ ⟨_, b, b'⟩⟩
    comp_add _ _ _ f g h := Arrow.ext fun _ m => let ⟨_, a⟩ := f.total m; let ⟨_, b⟩ := g.total (f.mem a).2; let ⟨_, c⟩ := h.total (f.mem a).2
      ⟨_, ⟨_, a, add_rel b c⟩, add_rel ⟨_, a, b⟩ ⟨_, a, c⟩⟩ }

def ker (f : E ⟶ F) : Fam L E.shape := (Def₂.dom (r := fun x y => f.rel x y ∧ y ∈ (⊥ : Fam L _)) (Def.and f.defn ((Fam.def ⊥).app .inr))).choose
def range (f : E ⟶ F) : Fam L F.shape := f.defn.flip.dom.choose

theorem mem_ker : x ∈ ker f ↔ f.rel x 0 := by unfold ker; generalize_proofs h; exact (h.choose_spec x).trans (by simp)
theorem mem_range : y ∈ range f ↔ ∃ x, f.rel x y := f.defn.flip.dom.choose_spec y
theorem Arrow.ker_iff (f : E ⟶ F) (h : f.rel x y) : x ∈ ker f ↔ y ∈ F.bot := by rw [mem_ker, f.congr h (by simp), sub_zero]

theorem le_ker (f : E ⟶ F) : E.bot ≤ ker f := fun _ m => mem_ker.2 ((f.null m).2 (zero_mem _))
theorem ker_le (f : E ⟶ F) : ker f ≤ E.top := fun _ m => (f.mem (mem_ker.1 m)).1
theorem le_range (f : E ⟶ F) : F.bot ≤ range f := fun _ m => mem_range.2 ⟨0, (f.null (zero_mem _)).2 m⟩
theorem range_le (f : E ⟶ F) : range f ≤ F.top := fun _ m => (f.mem (mem_range.1 m).choose_spec).2
theorem range_comp_le (f : E ⟶ F) (g : F ⟶ G) : range (f ≫ g) ≤ range g := fun _ m => let ⟨_, y, _, h⟩ := mem_range.1 m; mem_range.2 ⟨y, h⟩

theorem comp_eq_zero {g : F ⟶ G} : f ≫ g = 0 ↔ range f ≤ ker g := by
  refine ⟨fun e y m => ?_, fun l => Arrow.ext fun x m => ⟨0, (f.total m).imp fun y h => ⟨h, mem_ker.1 (l (mem_range.2 ⟨x, h⟩))⟩, zero_rel m⟩⟩
  obtain ⟨⟨x, h⟩, z, k⟩ := And.intro (mem_range.1 m) (g.total (range_le f m))
  exact (Arrow.ker_iff g k).2 (show (0 : E ⟶ G).rel x z from e ▸ ⟨y, h, k⟩).2

theorem exists_lift {k : G ⟶ F} (i : ker k ≤ G.bot) (l : range f ≤ range k) : ∃ u, u ≫ k = f := by
  have e {x y} (h : f.rel x y) := mem_range.1 (l (mem_range.2 ⟨x, h⟩))
  exact (exists_arrow (f.defn.comp k.defn.flip) (fun x m => (f.total m).elim fun y h => (e h).imp fun _ a => ⟨(k.mem a).1, y, h, a⟩)
    fun x m z ⟨y, a, b⟩ => i ((Arrow.ker_iff k b).2 ((f.null m).1 a))).imp fun u h =>
      Arrow.eq_of_le fun x y a => (e a).imp fun z b => ⟨h x (f.mem a).1 z ⟨y, a, b⟩, b⟩

theorem exists_desc {q : E ⟶ G} (i : G.top ≤ range q) (l : ker q ≤ ker f) : ∃ u, q ≫ u = f :=
  (exists_arrow (q.defn.flip.comp f.defn) (fun _ m => (mem_range.1 (i m)).elim fun x h => (f.total (q.mem h).1).imp fun _ a => ⟨(f.mem a).2, x, h, a⟩)
    fun _ m _ ⟨_, a, b⟩ => (Arrow.ker_iff f b).1 (l ((Arrow.ker_iff q a).2 m))).imp fun _ h =>
      Arrow.eq_of_le fun x y a => (q.total (f.mem a).1).imp fun z b => ⟨b, h z (q.mem b).2 y ⟨x, b, a⟩⟩

section
variable {X' X Y' Y : Fam L s} {a : X' ≤ X} {b : Y' ≤ Y}

def incl (l' : X' ≤ Y') (l : X ≤ Y) : (⟨s, X', X, a⟩ : Obj L) ⟶ ⟨s, Y', Y, b⟩ := select .id (by simpa) (by simpa)

theorem incl_selects (l' : X' ≤ Y') (l : X ≤ Y) : (incl (a := a) (b := b) l' l).Selects .id := by apply selects

theorem incl_rel {l' : X' ≤ Y'} {l : X ≤ Y} {x y} : (incl (a := a) (b := b) l' l).rel x y ↔ x ∈ X ∧ x - y ∈ Y' :=
  ⟨fun h => ⟨(Arrow.mem _ h).1, (Arrow.congr _ (incl_selects l' l x (Arrow.mem _ h).1) (by simp)).1 h⟩,
    fun h => (Arrow.congr _ (incl_selects l' l x h.1) (by simp)).2 h.2⟩

@[simp] theorem ker_incl (l' : X' ≤ Y') (l : X ≤ Y) : ker (incl (a := a) (b := b) l' l) = X ⊓ Y' :=
  SetLike.ext fun _ => mem_ker.trans (by simp [incl_rel])
@[simp] theorem range_incl (l' : X' ≤ Y') (l : X ≤ Y) : range (incl (a := a) (b := b) l' l) = X ⊔ Y' :=
  SetLike.ext fun y => mem_range.trans (by simp only [incl_rel, Fam.mem_sup, sub_mem_comm_iff (a := y)])

end

theorem exists_sub_of_le {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ (K : Obj L) (k : K ⟶ E), ker k ≤ K.bot ∧ range k = X :=
  ⟨⟨_, _, X, a⟩, incl (b := E.le) le_rfl b, (ker_incl ..).trans_le inf_le_right, (range_incl ..).trans (sup_eq_left.2 a)⟩

theorem exists_quot_of_le {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ (Q : Obj L) (q : E ⟶ Q), Q.top ≤ range q ∧ ker q = X :=
  ⟨⟨_, X, _, b⟩, incl (a := E.le) a le_rfl, le_sup_left.trans (range_incl ..).ge, (ker_incl ..).trans (inf_eq_right.2 b)⟩

theorem eq_zero_iff : f = 0 ↔ range f ≤ F.bot :=
  ⟨by rintro rfl y m; exact (mem_range.1 m).choose_spec.2, fun l => (Arrow.eq_of_le (f := (0 : E ⟶ F)) fun x _ h => ⟨(f.mem h).1, l (mem_range.2 ⟨x, h⟩)⟩).symm⟩

theorem eq_zero_iff' : f = 0 ↔ E.top ≤ ker f :=
  ⟨by rintro rfl x m; exact mem_ker.2 (zero_rel m), fun l => Arrow.ext fun _ m => ⟨0, mem_ker.1 (l m), zero_rel m⟩⟩

theorem mono_iff : Mono f ↔ ker f ≤ E.bot := by
  refine ⟨fun _ => ?_, fun l => Preadditive.mono_of_cancel_zero _ fun g e => eq_zero_iff.2 ((comp_eq_zero.1 e).trans l)⟩
  obtain ⟨K, k, -, e⟩ := exists_sub_of_le (le_ker f) (ker_le f)
  exact e ▸ eq_zero_iff.1 (zero_of_comp_mono f (comp_eq_zero.2 e.le))

theorem epi_iff : Epi f ↔ F.top ≤ range f := by
  refine ⟨fun _ => ?_, fun l => Preadditive.epi_of_cancel_zero _ fun g e => eq_zero_iff'.2 (l.trans (comp_eq_zero.1 e))⟩
  obtain ⟨Q, q, -, e⟩ := exists_quot_of_le (le_range f) (range_le f)
  exact e ▸ eq_zero_iff'.1 (zero_of_epi_comp f (comp_eq_zero.2 e.ge))

def isKernel {g : F ⟶ G} [Mono f] (e : range f = ker g) : IsLimit (KernelFork.ofι f (comp_eq_zero.2 e.le)) :=
  KernelFork.IsLimit.ofι' _ _ fun _ h => Classical.indefiniteDescription _ (exists_lift (mono_iff.1 ‹_›) (e ▸ comp_eq_zero.1 h))

def isCokernel {g : F ⟶ G} [Epi g] (e : range f = ker g) : IsColimit (CokernelCofork.ofπ g (comp_eq_zero.2 e.le)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun _ h => Classical.indefiniteDescription _ (exists_desc (epi_iff.1 ‹_›) (e ▸ comp_eq_zero.1 h))

instance : HasZeroObject (Obj L) := ⟨⟨.unit, ⊥, ⊥, le_rfl⟩, (IsZero.iff_id_eq_zero _).2 (eq_zero_iff.2 (range_le _))⟩

instance : HasLimit (pair E F) := by
  let S : Obj L := ⟨.sum E.shape F.shape, E.bot.comap .inl ⊓ F.bot.comap .inr, E.top.comap .inl ⊓ F.top.comap .inr,
    inf_le_inf ((Fam.gc _).monotone_u E.le) ((Fam.gc _).monotone_u F.le)⟩
  obtain ⟨p : S ⟶ E, hp⟩ := exists_select (E := S) (F := E) .inl ((Fam.gc _).l_le inf_le_left) ((Fam.gc _).l_le inf_le_left)
  obtain ⟨q : S ⟶ F, hq⟩ := exists_select (E := S) (F := F) .inr ((Fam.gc _).l_le inf_le_right) ((Fam.gc _).l_le inf_le_right)
  have lift {G : Obj L} (f : G ⟶ E) (g : G ⟶ F) : ∃ u : G ⟶ S, u ≫ p = f ∧ u ≫ q = g := by
    have top {x y z} (a : f.rel x y) (b : g.rel x z) : join y z ∈ S.top := by simpa [S] using ⟨(f.mem a).2, (g.mem b).2⟩
    obtain ⟨u, h⟩ := exists_arrow (E := G) (F := S) (r := fun x z => f.rel x (pull .inl z) ∧ g.rel x (pull .inr z))
      ((f.defn.app .inl (.comp .inr .inl)).and (g.defn.app .inl (.comp .inr .inr)))
      (fun x m => let ⟨_, a⟩ := f.total m; let ⟨_, b⟩ := g.total m; ⟨_, top a b, a, b⟩) fun x m z => by simp [S, f.null m, g.null m]
    exact ⟨u, Arrow.eq_of_le fun x y a => (g.total (f.mem a).1).elim fun z b => ⟨join y z, h x (f.mem a).1 _ ⟨a, b⟩, hp _ (top a b)⟩,
      Arrow.eq_of_le fun x z b => (f.total (g.mem b).1).elim fun y a => ⟨join y z, h x (f.mem a).1 _ ⟨a, b⟩, hq _ (top a b)⟩⟩
  have uniq {G : Obj L} (u : G ⟶ S) (a : u ≫ p = 0) (b : u ≫ q = 0) : u = 0 := eq_zero_iff.2 fun z m => by
    simpa [S] using ⟨(Arrow.ker_iff p (hp z (range_le u m))).1 (comp_eq_zero.1 a m), (Arrow.ker_iff q (hq z (range_le u m))).1 (comp_eq_zero.1 b m)⟩
  choose u a b using @lift
  exact ⟨_, BinaryFan.IsLimit.mk (BinaryFan.mk (P := S) p q) u a b fun f g v h k => sub_eq_zero.1 (uniq _
    ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 (h.trans (a f g).symm))) ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 (k.trans (b f g).symm))))⟩

instance : Abelian (Obj L) where
  has_finite_products := have := hasBinaryProducts_of_hasLimit_pair (Obj L); hasFiniteProducts_of_has_binary_and_terminal
  has_kernels := ⟨fun f => let ⟨_, _, i, e⟩ := exists_sub_of_le (le_ker f) (ker_le f); have := mono_iff.2 i; ⟨_, isKernel e⟩⟩
  has_cokernels := ⟨fun f => let ⟨_, _, i, e⟩ := exists_quot_of_le (le_range f) (range_le f); have := epi_iff.2 i; ⟨_, isCokernel e.symm⟩⟩
  normalMonoOfMono f _ := let ⟨_, _, _, e⟩ := exists_quot_of_le (le_range f) (range_le f); ⟨_, _, _, isKernel e.symm⟩
  normalEpiOfEpi f _ := let ⟨_, _, _, e⟩ := exists_sub_of_le (le_ker f) (ker_le f); ⟨_, _, _, isCokernel e⟩

theorem range_epi_comp (f : E ⟶ F) [Epi f] (g : F ⟶ G) : range (f ≫ g) = range g := (range_comp_le f g).antisymm fun _ m =>
  let ⟨y, h⟩ := mem_range.1 m; mem_range.2 ((mem_range.1 (epi_iff.1 ‹_› (g.mem h).1)).imp fun _ k => ⟨y, k, h⟩)

theorem range_eq_ker {S : ShortComplex (Obj L)} (h : S.ShortExact) : range S.f = ker S.g := by
  obtain ⟨K, k, -, e⟩ := exists_sub_of_le (le_ker S.g) (ker_le S.g)
  have := h.mono_f
  obtain ⟨u, rfl⟩ := h.exact.lift' k (comp_eq_zero.2 e.le)
  exact (comp_eq_zero.1 S.zero).antisymm (e ▸ range_comp_le ..)

end GaussianFoundations.Converse
end
end

-- CategoriesAndStructures/CategoryOfStructure/ProductOfFamilies.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open Lin.Sub Sheaf Function Equiv
open Shape (Map shift split)
variable {L : Lin} [World L] [Sheaves L] {s t u v : Shape} {T : Grade} {α κ : Type} [Fintype α] [Finite κ]

theorem sigma_product {ι : α → Type} [∀ a, Finite (ι a)] {F : ∀ a, L.Sheaf (ι a)} {G : L.Sheaf κ} (h : ∀ a, Sheaf.Apart (F a) G) :
    Sheaves.product (sigma F) G = (sigma fun a => Sheaves.product (F a) G).reindex (sigmaProdDistrib ι κ).symm := by
  have k : Sheaf.Apart (sigma F) G := (ApartFrom G).sigma h
  have l : Sheaves.product (sigma F) G ≤ (sigma fun a => Sheaves.product (F a) G).reindex (sigmaProdDistrib ι κ).symm := fun x m => mem_reindex.2 <| mem_sigma.2 fun a => by
    rw [← map_pull_sigma F a, map_product _ k]; exact ⟨x, m, by simp⟩
  refine eq_of_le l (sat_eq_of_rk_le l ?_).ge ?_
  · simp [rk_product k, rk_product (h _), Finset.sum_mul]
  · simp [height_product k, height_product (h _), Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

namespace Fam
variable (X X' : Fam L s) (Y Y' : Fam L t) (Z : Fam L u)

theorem lies_compl (d : Split T) : Lies (sites d.1.1)ᶜ (Y.fib d.2) := Lies.compl (Y.lies _) (Good.disjoint (d.add ▸ T.2))
theorem apart (d : Split T) : Sheaf.Apart (X.fib d.1) (Y.fib d.2) := ⟨_, X.lies _, Y.lies_compl d⟩

def prod : Fam L (s.prod t) := ⟨fun T => (sigma fun d : Split T => Sheaves.product (X.fib d.1) (Y.fib d.2)).reindex split, fun {g T T'} h x m => by
  simp only [Lax.map_reindex, Lax.map_sigma, move_product, mem_reindex, mem_sigma] at m ⊢
  intro d
  have := m ⟨d.1.move g, d.2.move g, by simp [← h, ← d.add, Grade.move]⟩
  rwa [X.fib_move (T := d.1) (g := g) rfl, Y.fib_move (T := d.2) (g := g) rfl, reindex_product_left, reindex_product_right, mem_reindex, mem_reindex] at this⟩

theorem fib_prod : (X.prod Y).fib T = (sigma fun d : Split T => Sheaves.product (X.fib d.1) (Y.fib d.2)).reindex split := rfl

@[simp] theorem bot_prod : (⊥ : Fam L s).prod Y = ⊥ := ext_fib (by simp [fib_prod])
@[simp] theorem prod_bot : X.prod (⊥ : Fam L t) = ⊥ := ext_fib (by simp [fib_prod])

theorem sup_prod : (X ⊔ X').prod Y = X.prod Y ⊔ X'.prod Y :=
  ext_fib (by simp [fib_prod, sup_product (X.apart Y _) (X'.apart Y _), sigma_sup, reindex_sup])

theorem prod_sup : X.prod (Y ⊔ Y') = X.prod Y ⊔ X.prod Y' :=
  ext_fib (by simp [fib_prod, product_sup (X.apart Y _) (X.apart Y' _), sigma_sup, reindex_sup])

theorem map_prod (p : Map u s) (q : Map v t) : (X.prod Y).map (p.prod q) = (X.map p).prod (Y.map q) := ext_fib fun T => by
  simp only [fib_map, fib_prod, map_product_map _ _ (X.apart Y _), sigma_map]
  apply GaussianFoundations.Lin.Sub.ext; intro x
  simp only [mem_reindex, Lin.Sub.mem_map, Mat.sigma_app, Mat.tens_app, Mat.pull_app]
  rw [(split (s := s) (t := t) (T := T)).injective.surjective_comp_right.exists]
  exact exists_congr fun y => .and .rfl split.surjective.injective_comp_right.eq_iff.symm

variable {X X' Y Y' Z}

theorem prod_mono (h : X' ≤ X) (k : Y' ≤ Y) : X'.prod Y' ≤ X.prod Y := by
  rw [← sup_eq_right.2 h, ← sup_eq_right.2 k, sup_prod, prod_sup]; exact le_sup_left.trans le_sup_left

theorem mem_prod {z} : z ∈ X.prod Y ↔ ∀ T (d : Split T), (fun p => z T (split ⟨d, p⟩)) ∈ Sheaves.product (X.fib d.1) (Y.fib d.2) := by simp [mem_iff, fib_prod]

theorem swap_mem {z} (h : z ∈ X.prod Y) : pull .swap z ∈ Y.prod X := mem_prod.2 fun T d => by
  rw [product_comm, mem_reindex]; exact mem_prod.1 h T ⟨d.2, d.1, (add_comm ..).trans d.add⟩

theorem swap_mem_iff {z} : pull .swap z ∈ Y.prod X ↔ z ∈ X.prod Y := ⟨swap_mem, swap_mem⟩

theorem mem_triple {z} : z ∈ (X.prod Y).prod Z ↔ ∀ (T A B C : Grade) (h : A.1 + B.1 + C.1 = T.1),
    (fun p => z T ⟨((p.1.1.1, p.1.2.1), p.2.1), by simp [p.1.1.2, p.1.2.2, p.2.2, h]⟩) ∈ Sheaves.product (Sheaves.product (X.fib A) (Y.fib B)) (Z.fib C) := by
  refine mem_prod.trans (forall_congr' fun T => ?_)
  have a (d : Split T) (e : Split d.1) : Sheaf.Apart (Sheaves.product (X.fib e.1) (Y.fib e.2)) (Z.fib d.2) := by
    rw [← map_pull_sigma (fun e : Split d.1 => Sheaves.product (X.fib e.1) (Y.fib e.2))]
    exact (ApartFrom _).map ((apart_reindex _).1 ((X.prod Y).apart Z d))
  simp only [fib_prod, reindex_product_left, sigma_product (a _), mem_reindex, mem_sigma]
  exact ⟨fun h A B C e => h (.of _ _ e) ⟨A, B, rfl⟩, fun h d e => h e.1 e.2 d.2 (by rw [e.add, d.add])⟩

theorem assoc_mem_iff {z} : pull .assoc z ∈ (X.prod Y).prod Z ↔ z ∈ X.prod (Y.prod Z) := by
  rw [← swap_mem_iff (z := z), mem_triple, mem_triple]
  have e A B C := (product_comm (Sheaves.product (Y.fib B) (Z.fib C)) (X.fib A)).trans (congrArg _ (product_assoc ..))
  refine ⟨fun h T B C A k => ?_, fun h T A B C k => ?_⟩
  · rw [e, mem_reindex, mem_reindex]; exact h T A B C ((add_rotate ..).trans k)
  · have := h T B C A ((add_rotate ..).symm.trans k); rwa [e, mem_reindex, mem_reindex] at this

theorem snd_mem_iff {x} : pull .snd x ∈ prod ⊤ X ↔ x ∈ X := by
  simp only [mem_prod, fib_top, top_product, mem_right]
  refine ⟨fun h T => h T (.of 0 T.1 (zero_add _)) ⟨(), rfl⟩, fun h T ⟨A, B, e⟩ i => ?_⟩
  obtain rfl : B = T := Grade.ext (by simpa [← show 0 = A.1 from i.2] using e)
  exact h B

theorem map_swap : (X.prod Y).map .swap = Y.prod X :=
  le_antisymm ((gc _).l_le fun _ h => mem_comap.2 (swap_mem h)) fun _ h => pull_mem .swap (swap_mem h)

theorem map_prodAssocInv : ((X.prod Y).prod Z).map .prodAssocInv = X.prod (Y.prod Z) :=
  le_antisymm ((gc _).l_le fun _ h => mem_comap.2 (assoc_mem_iff.1 h)) fun _ h => pull_mem .prodAssocInv (assoc_mem_iff.2 h)

theorem map_unit : (prod ⊤ X).map .unit = X :=
  le_antisymm ((gc _).l_le fun _ h => mem_comap.2 (snd_mem_iff.1 h)) fun _ h => pull_mem .unit (snd_mem_iff.2 h)

theorem mem_ker_prod {p : Map u s} {z} (h : z ∈ X.prod Y) (e : pull (p.prod .id) z = 0) : z ∈ (X ⊓ comap p ⊥).prod Y := mem_prod.2 fun T d => by
  have := inf_sheaf_product (X := Lin.Sub.ker (.pull (p.fib d.1))) (X.apart Y d) (by rw [sheaf_ker]; exact (comap p ⊥).apart Y d)
  rw [sheaf_ker] at this
  refine this.ge ⟨mem_prod.1 h T d, mem_left.2 fun k => ?_⟩
  rw [Lin.Sub.mem_comap, Mat.pull_app]; exact funext fun i => congrFun₂ e T (split ⟨d, i, k⟩)

theorem mem_of_pull_left {p : Map u s} {z} (h : z ∈ X.prod Y) (l : Z ≤ X.map p) (m : pull (p.prod .id) z ∈ Z.prod Y) : z ∈ (X ⊓ Z.comap p).prod Y := by
  have : (X ⊓ Z.comap p).map p = Z := ext_fib fun T => (map_inf_comap ..).trans (inf_eq_right.2 (le_iff.1 l T))
  obtain ⟨y, k, e⟩ := mem_map.1 (show pull (p.prod .id) z ∈ ((X ⊓ Z.comap p).prod Y).map (p.prod .id) by rwa [map_prod, this, map_id])
  have := mem_ker_prod (p := p) (sub_mem h (prod_mono inf_le_left le_rfl k)) (by simp [e])
  simpa using add_mem (prod_mono (inf_le_inf_left _ ((gc p).monotone_u bot_le)) le_rfl this) k

theorem mem_of_pull_right {p : Map u t} {z} (h : z ∈ X.prod Y) (l : Z ≤ Y.map p) (m : pull (.prod .id p) z ∈ X.prod Z) : z ∈ X.prod (Y ⊓ Z.comap p) :=
  swap_mem_iff.1 (mem_of_pull_left (swap_mem h) l (swap_mem m))

theorem exists_mem {x} (h : x ∈ X.fib T) : ∃ y ∈ X, y T = x := by
  classical exact ⟨Pi.single T x, fun T' => by obtain rfl | e := eq_or_ne T' T <;> simp [*], by simp⟩

theorem pull_add_pull {p q r : Map u t} (h : ∀ y ∈ Y, pull p y + pull q y = pull r y) {z} (m : z ∈ X.prod Y) :
    pull (.prod .id p) z + pull (.prod .id q) z = pull (.prod .id r) z := by
  ext T j; obtain ⟨⟨d, i, k⟩, rfl⟩ := split.surjective j
  obtain ⟨y, m, e⟩ := exists_mem (mem_right.1 (product_le_right _ _ (mem_prod.1 m T d)) i)
  have : y d.2 _ + y d.2 _ = y d.2 _ := congrFun₂ (h y m) d.2 k
  rwa [e] at this

def Saturated (X' X : Fam L s) : Prop := ∀ T, X.fib T ⊓ sheaf (sat (X'.fib T)) = X'.fib T

theorem Saturated.flat (h : Saturated X' X) (l : Y' ≤ Y) {z} (a : z ∈ X.prod Y') (b : z ∈ X'.prod Y) : z ∈ X'.prod Y' :=
  swap_mem_iff.1 <| mem_prod.2 fun T d => by
    have k (Y : Fam L t) : Sheaf.Apart (Y.fib d.1) (sheaf (sat (X'.fib d.2))) := ⟨_, Y.lies _, lies_sheaf (Lies.on_sat (X'.lies_compl d))⟩
    have := product_inf_product (Y.apart X d) (Y'.apart X d) (k Y) (k Y') (le_iff.1 l _)
    rw [h] at this; exact this.le ⟨mem_prod.1 (swap_mem a) T d, mem_prod.1 (swap_mem b) T d⟩

end Fam
end GaussianFoundations.Converse
end
end

-- CategoriesAndStructures/CategoryOfStructure/Monoidal.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits
open Shape (Map)
variable {L : Lin} [World L] [Sheaves L] {s t : Shape} {E F G H : Obj L} {P : Fam L s} {Q : Fam L t}

abbrev Obj.tensor (E F : Obj L) : Obj L :=
  ⟨_, E.bot.prod F.top ⊔ E.top.prod F.bot, E.top.prod F.top, sup_le (Fam.prod_mono E.le le_rfl) (Fam.prod_mono le_rfl F.le)⟩

variable (L) in
abbrev free (s : Shape) : Obj L := ⟨s, ⊥, ⊤, bot_le⟩

structure Spans (f : E ⟶ F) (P : Fam L s) (p : Map E.shape s) (q : Map F.shape s) : Prop where
  rel : ∀ z ∈ P, f.rel (pull p z) (pull q z)
  onto : P.map p = E.top

def graph (f : E ⟶ F) : Fam L (.sum E.shape F.shape) := f.defn.choose

@[simp] theorem mem_graph {f : E ⟶ F} {z} : z ∈ graph f ↔ f.rel (pull .inl z) (pull .inr z) := f.defn.choose_spec z

namespace Spans
variable {f g : E ⟶ F} {p : Map E.shape s} {q : Map F.shape s}

theorem of (rel : ∀ z ∈ P, f.rel (pull p z) (pull q z)) (onto : ∀ x ∈ E.top, ∃ z ∈ P, pull p z = x) : Spans f P p q :=
  ⟨rel, le_antisymm ((Fam.gc p).l_le fun z m => Fam.mem_comap.2 (f.mem (rel z m)).1) fun x m => Fam.mem_map.2 (onto x m)⟩

theorem ext (h : Spans f P p q) (k : ∀ z ∈ P, g.rel (pull p z) (pull q z)) : f = g := Arrow.ext fun x a => by
  obtain ⟨z, m, rfl⟩ := Fam.mem_map.1 (h.onto.ge a); exact ⟨_, h.rel z m, k z m⟩

theorem range_eq (h : Spans f P p q) : range f = P.map q ⊔ F.bot := by
  refine le_antisymm (fun y m => ?_) (sup_le ((Fam.gc q).l_le fun z m => Fam.mem_comap.2 (mem_range.2 ⟨_, h.rel z m⟩)) (le_range f))
  obtain ⟨x, a⟩ := mem_range.1 m
  obtain ⟨z, m, rfl⟩ := Fam.mem_map.1 (h.onto.ge (f.mem a).1)
  exact Fam.mem_sup.2 ⟨_, Fam.pull_mem q m, (Arrow.congr f a (by simp)).1 (h.rel z m)⟩

theorem natural {g : G ⟶ H} {a : E ⟶ G} {b : F ⟶ H} {p' q' i j} (h : Spans f P p q) (k : Spans g Q p' q') (ha : a.Selects i) (hb : b.Selects j)
    {m} (e : P.map m = Q) (u : m.comp p' = p.comp i) (v : m.comp q' = q.comp j) : f ≫ b = a ≫ g :=
  ext (q := q.comp j) ⟨fun z n => ⟨_, h.rel z n, hb _ (f.mem (h.rel z n)).2⟩, h.onto⟩ fun z n =>
    ⟨_, ha _ (f.mem (h.rel z n)).1, by rw [← pull_comp, ← u, ← v]; exact k.rel _ (e.le (Fam.pull_mem m n))⟩

end Spans

theorem spans (f : E ⟶ F) : Spans f (graph f) .inl .inr := .of (by simp) fun x m => (f.total m).elim fun y h => ⟨join x y, by simpa⟩

theorem Arrow.Selects.spans {f : E ⟶ F} {p} (h : f.Selects p) : Spans f E.top .id p := ⟨h, Fam.map_id⟩
theorem id_selects (E : Obj L) : Arrow.Selects (𝟙 E) .id := fun _ => Arrow.id_rel

theorem exists_tensorHom (f : E ⟶ F) (g : G ⟶ H) :
    ∃ h : E.tensor G ⟶ F.tensor H, ∀ z ∈ (graph f).prod (graph g), h.rel (pull (.prod .inl .inl) z) (pull (.prod .inr .inr) z) := by
  have top {E F : Obj L} (f : E ⟶ F) : (graph f).map .inr ≤ F.top := le_sup_left.trans ((spans f).range_eq ▸ range_le f)
  have bot {E F : Obj L} (f : E ⟶ F) : (graph f ⊓ E.bot.comap .inl).map .inr ≤ F.bot := (Fam.gc _).l_le fun z m => by
    simp only [Fam.mem_inf, mem_graph, Fam.mem_comap] at m ⊢; exact (f.null m.2).1 m.1
  let B := (graph f).prod (graph g)
  let A := (graph f ⊓ E.bot.comap .inl).prod (graph g) ⊔ (graph f).prod (graph g ⊓ G.bot.comap .inl)
  have onto : B.map (.prod .inl .inl) = (E.tensor G).top := by rw [Fam.map_prod, (spans f).onto, (spans g).onto]
  have step {s} (p : Map s _) (h : ∀ z ∈ B, pull p z = 0 → z ∈ A) {z} (m : z ∈ B) (k : pull p z ∈ A.map p) : z ∈ A := by
    obtain ⟨y, k, e⟩ := Fam.mem_map.1 k
    have l : A ≤ B := sup_le (Fam.prod_mono inf_le_left le_rfl) (Fam.prod_mono le_rfl inf_le_left)
    simpa using add_mem (h _ (sub_mem m (l k)) (by simp [e])) k
  refine (exists_arrow (E := E.tensor G) (F := F.tensor H) (Def₂.comp (r := fun x z => z ∈ B ∧ pull (.prod .inl .inl) z = x)
    ((B.def.app .inr).and (def_pull _).flip) (def_pull (.prod .inr .inr))) (fun x m => ?_) ?_).imp
      fun h k z m => k _ (onto.le (Fam.pull_mem _ m)) _ ⟨z, ⟨m, rfl⟩, rfl⟩
  · obtain ⟨z, h⟩ := Fam.mem_map.1 (onto.ge m)
    exact ⟨_, Fam.prod_mono (top f) (top g) ((Fam.map_prod ..).le (Fam.pull_mem _ h.1)), z, h, rfl⟩
  rintro _ n _ ⟨z, ⟨m, rfl⟩, rfl⟩
  have : A.map (.prod .inr .inr) ≤ (F.tensor H).bot := by
    rw [(Fam.gc _).l_sup, Fam.map_prod, Fam.map_prod]; exact sup_le_sup (Fam.prod_mono (bot f) (top g)) (Fam.prod_mono (top f) (bot g))
  refine this (Fam.pull_mem _ (step (.prod .inl .inl) (fun z m e => step (.prod .inl .id) (fun z m e => ?_) m ?_) m ?_))
  · exact le_sup_left (α := Fam L _) (Fam.mem_of_pull_left m (E.le.trans (spans f).onto.ge) (by simp [e]))
  · rw [(Fam.gc _).l_sup, Fam.map_prod, Fam.map_prod, Fam.map_id, Fam.map_id]
    refine le_sup_right (α := Fam L _) (Fam.mem_of_pull_right ?_ (G.le.trans (spans g).onto.ge) (show pull (.prod .inl .inl) z ∈ _ from e ▸ zero_mem _))
    simpa [B, Fam.map_prod] using Fam.pull_mem (.prod .inl .id) m
  · have e {E F : Obj L} (f : E ⟶ F) : (graph f ⊓ E.bot.comap .inl).map .inl = E.bot :=
      Fam.ext_fib fun T => (Lin.Sub.map_inf_comap ..).trans (inf_eq_right.2 (Fam.le_iff.1 (E.le.trans (spans f).onto.ge) T))
    rwa [(Fam.gc _).l_sup, Fam.map_prod, Fam.map_prod, e, e, (spans f).onto, (spans g).onto]

def mul (f : E ⟶ F) (g : G ⟶ H) : E.tensor G ⟶ F.tensor H := (exists_tensorHom f g).choose

theorem Spans.mul {f : E ⟶ F} {g : G ⟶ H} {p q p' q'} (h : Spans f P p q) (k : Spans g Q p' q') :
    Spans (mul f g) (P.prod Q) (p.prod p') (q.prod q') :=
  ⟨fun z m => (exists_tensorHom f g).choose_spec (pull (.prod (p.elim q) (p'.elim q')) z) <|
    Fam.prod_mono ((Fam.gc _).l_le fun z m => Fam.mem_comap.2 (mem_graph.2 (h.rel z m)))
      ((Fam.gc _).l_le fun z m => Fam.mem_comap.2 (mem_graph.2 (k.rel z m))) ((Fam.map_prod _ _ (p.elim q) (p'.elim q')).le (Fam.pull_mem _ m)),
    by rw [Fam.map_prod, h.onto, k.onto]⟩

namespace Arrow.Selects
variable {f f' : E ⟶ F} {p p' : Map F.shape E.shape}

theorem mul {g : G ⟶ H} {q} (h : f.Selects p) (k : g.Selects q) : (mul f g).Selects (p.prod q) := (h.spans.mul k.spans).rel
theorem comp {g : F ⟶ G} {q} (h : f.Selects p) (k : g.Selects q) : (f ≫ g).Selects (p.comp q) := fun x m => ⟨_, h x m, k _ (f.mem (h x m)).2⟩
theorem ext (h : f.Selects p) (k : f'.Selects p') (e : p = p') : f = f' := h.spans.ext (e ▸ k)

theorem mem_ker (h : f.Selects p) {x} : x ∈ ker f ↔ x ∈ E.top ∧ pull p x ∈ F.bot :=
  (and_iff_right_of_imp (ker_le f ·)).symm.trans (and_congr_right fun m => Arrow.ker_iff f (h x m))

end Arrow.Selects

theorem exists_iso (p : Map F.shape E.shape) (q : Map E.shape F.shape) (a : p.comp q = .id) (b : q.comp p = .id)
    (h : E.top.map p = F.top) (k : E.bot.map p = F.bot) : ∃ e : E ≅ F, e.hom.Selects p ∧ e.inv.Selects q := by
  have l (X : Fam L _) : (X.map p).map q ≤ X := fun x => by simp [Fam.mem_map, ← pull_comp, a]
  obtain ⟨⟨f, u⟩, g, v⟩ := And.intro (exists_select p h.le k.le) (exists_select q (h ▸ l _) (k ▸ l _))
  exact ⟨⟨f, g, (u.comp v).ext (id_selects _) a, (v.comp u).ext (id_selects _) b⟩, u, v⟩

theorem exists_assoc (E F G : Obj L) : ∃ e : (E.tensor F).tensor G ≅ E.tensor (F.tensor G), e.hom.Selects .prodAssocInv ∧ e.inv.Selects .assoc :=
  exists_iso _ _ rfl rfl Fam.map_prodAssocInv (by simp only [Fam.sup_prod, Fam.prod_sup, (Fam.gc _).l_sup, Fam.map_prodAssocInv, sup_assoc])

theorem exists_swap (E F : Obj L) : ∃ e : E.tensor F ≅ F.tensor E, e.hom.Selects .swap ∧ e.inv.Selects .swap :=
  exists_iso _ _ rfl rfl Fam.map_swap (by simp only [(Fam.gc _).l_sup, Fam.map_swap, sup_comm])

theorem exists_unitor (E : Obj L) : ∃ e : (free L .unit).tensor E ≅ E, e.hom.Selects .unit ∧ e.inv.Selects .snd :=
  exists_iso _ _ rfl rfl Fam.map_unit (by simpa using Fam.map_unit)

def assoc (E F G : Obj L) := (exists_assoc E F G).choose
def comm (E F : Obj L) := (exists_swap E F).choose
def unitor (E : Obj L) := (exists_unitor E).choose

theorem assoc_selects (E F G : Obj L) : (assoc E F G).hom.Selects .prodAssocInv := (exists_assoc E F G).choose_spec.1
theorem assoc_inv_selects (E F G : Obj L) : (assoc E F G).inv.Selects .assoc := (exists_assoc E F G).choose_spec.2
theorem comm_selects (E F : Obj L) : (comm E F).hom.Selects .swap := (exists_swap E F).choose_spec.1
theorem unitor_selects (E : Obj L) : (unitor E).hom.Selects .unit := (exists_unitor E).choose_spec.1

theorem comm_natural (f : E ⟶ F) (g : G ⟶ H) : mul f g ≫ (comm F H).hom = (comm E G).hom ≫ mul g f :=
  ((spans f).mul (spans g)).natural ((spans g).mul (spans f)) (comm_selects _ _) (comm_selects _ _) Fam.map_swap rfl rfl

theorem comm_natural_assoc (f : E ⟶ F) (g : G ⟶ H) {T : Obj L} (u : _ ⟶ T) :
    mul f g ≫ (comm F H).hom ≫ u = (comm E G).hom ≫ mul g f ≫ u := by
  simpa only [Category.assoc] using (comm_natural f g) =≫ u

theorem unitor_natural (f : E ⟶ F) : mul (𝟙 _) f ≫ (unitor F).hom = (unitor E).hom ≫ f :=
  ((id_selects _).spans.mul (spans f)).natural (spans f) (unitor_selects _) (unitor_selects _) Fam.map_unit rfl rfl

theorem exists_spans (f : E ⟶ F) (g : F ⟶ G) : ∃ (s : Shape) (P : Fam L s) (p q r : _), Spans f P p q ∧ Spans (f ≫ g) P p r ∧ P.map (q.elim r) ≤ graph g := by
  let P : Fam L (.sum E.shape (.sum F.shape G.shape)) := (graph f).comap (.elim .inl (.comp .inr .inl)) ⊓ (graph g).comap .inr
  have e {z} : z ∈ P ↔ f.rel (pull .inl z) (pull .inl (pull .inr z)) ∧ g.rel (pull .inl (pull .inr z)) (pull .inr (pull .inr z)) := by
    simp only [P, Fam.mem_inf, Fam.mem_comap, mem_graph]; rfl
  have onto x (m : x ∈ E.top) : ∃ z ∈ P, pull .inl z = x := let ⟨z, y, h⟩ := (f ≫ g).total m; ⟨join x (join y z), e.2 h, rfl⟩
  exact ⟨_, P, .inl, .comp .inr .inl, .comp .inr .inr, .of (fun _ m => (e.1 m).1) onto, .of (fun _ m => ⟨_, e.1 m⟩) onto,
    (Fam.gc _).l_le fun _ m => Fam.mem_comap.2 (mem_graph.2 (e.1 m).2)⟩

instance instMonoidalCategoryStructObj : MonoidalCategoryStruct (Obj L) where
  tensorObj := .tensor
  whiskerLeft E _ _ := mul (𝟙 E)
  whiskerRight f E := mul f (𝟙 E)
  tensorHom := mul
  tensorUnit := free L .unit
  associator := assoc
  leftUnitor := unitor
  rightUnitor E := comm _ _ ≪≫ unitor E

open MonoidalCategory

instance : MonoidalCategory (Obj L) := .ofTensorHom
  (fun E F => ((id_selects E).mul (id_selects F)).ext (id_selects _) rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  (fun f g f' g' => by
    obtain ⟨⟨_, P, p, q, r, a, b, l⟩, _, Q, p', q', r', a', b', l'⟩ := And.intro (exists_spans f f') (exists_spans g g')
    exact ((b.mul b').ext (g := mul f g ≫ mul f' g') fun z m => ⟨_, (a.mul a').rel z m,
      ((spans f').mul (spans g')).rel _ (Fam.prod_mono l l' ((Fam.map_prod ..).le (Fam.pull_mem _ m)))⟩).symm)
  (fun f g h => (((spans f).mul (spans g)).mul (spans h)).natural ((spans f).mul ((spans g).mul (spans h)))
    (assoc_selects _ _ _) (assoc_selects _ _ _) Fam.map_prodAssocInv rfl rfl)
  unitor_natural
  (fun f => show mul f (𝟙 _) ≫ (comm _ _).hom ≫ (unitor _).hom = ((comm _ _).hom ≫ (unitor _).hom) ≫ f by
    rw [comm_natural_assoc, unitor_natural, Category.assoc])
  (by dsimp +instances only [instMonoidalCategoryStructObj]; (intros; apply Arrow.Selects.ext; (iterate 2 focus repeat with_reducible (first | exact id_selects _ | exact assoc_selects _ _ _ | exact assoc_inv_selects _ _ _ | exact comm_selects _ _ | exact unitor_selects _ | apply Arrow.Selects.comp | apply Arrow.Selects.mul)); rfl))
  (by dsimp +instances only [instMonoidalCategoryStructObj, Iso.trans_hom]; (intros; apply Arrow.Selects.ext; (iterate 2 focus repeat with_reducible (first | exact id_selects _ | exact assoc_selects _ _ _ | exact assoc_inv_selects _ _ _ | exact comm_selects _ _ | exact unitor_selects _ | apply Arrow.Selects.comp | apply Arrow.Selects.mul)); rfl))

instance : SymmetricCategory (Obj L) where
  braiding := comm
  braiding_naturality_right _ _ _ := comm_natural _
  braiding_naturality_left _ _ := comm_natural ..
  hexagon_forward E F G := by
    change (assoc E F G).hom ≫ (comm _ _).hom ≫ (assoc _ _ _).hom = mul (comm _ _).hom (𝟙 _) ≫ (assoc _ _ _).hom ≫ mul (𝟙 _) (comm _ _).hom
    (intros; apply Arrow.Selects.ext; (iterate 2 focus repeat with_reducible (first | exact id_selects _ | exact assoc_selects _ _ _ | exact assoc_inv_selects _ _ _ | exact comm_selects _ _ | exact unitor_selects _ | apply Arrow.Selects.comp | apply Arrow.Selects.mul)); rfl)
  hexagon_reverse E F G := by
    change (assoc E F G).inv ≫ (comm _ _).hom ≫ (assoc _ _ _).inv = mul (𝟙 _) (comm _ _).hom ≫ (assoc _ _ _).inv ≫ mul (comm _ _).hom (𝟙 _)
    (intros; apply Arrow.Selects.ext; (iterate 2 focus repeat with_reducible (first | exact id_selects _ | exact assoc_selects _ _ _ | exact assoc_inv_selects _ _ _ | exact comm_selects _ _ | exact unitor_selects _ | apply Arrow.Selects.comp | apply Arrow.Selects.mul)); rfl)
  symmetry E F := ((comm_selects E F).comp (comm_selects F E)).ext (id_selects _) rfl

theorem map_graph (f : E ⟶ F) : (graph f).map .inr = range f := (le_sup_left.trans (spans f).range_eq.ge).antisymm fun y m =>
  (mem_range.1 m).elim fun x h => Fam.mem_map.2 ⟨join x y, by simpa⟩

theorem range_mul (f : E ⟶ F) (g : G ⟶ H) : range (mul f g) = (range f).prod (range g) ⊔ (F.tensor H).bot := by
  rw [((spans f).mul (spans g)).range_eq, Fam.map_prod, map_graph, map_graph]

@[simp] theorem range_of_epi (f : E ⟶ F) [Epi f] : range f = F.top := (range_le f).antisymm (epi_iff.1 ‹_›)

set_option maxHeartbeats 520000 in
instance : (tensorLeft E).Additive := ⟨fun {F G f g} => by
  let P : Fam L (.sum (.sum F.shape G.shape) (.sum G.shape G.shape)) :=
    (graph (f + g)).comap .inl ⊓ (graph f).comap (.elim (.comp .inl .inl) (.comp .inr .inl)) ⊓ (graph g).comap (.elim (.comp .inl .inl) (.comp .inr .inr))
  obtain ⟨Q, hQ⟩ : Def fun z : Vec L (.sum (.sum F.shape G.shape) (.sum G.shape G.shape)) =>
      ∃ w ∈ (⊥ : Fam L _), pull .inr (pull .inl z) - pull .inl (pull .inr z) = pull .inr (pull .inr z) - w :=
    Def₂.dom (((Fam.def ⊥).app .inr).and (Def.sub (def_pull .id) (.comp .inl (.elim (.comp .inl .inr) (.comp .inr .inr))) (.elim (.comp .inl (.comp .inr .inl)) .inr)))
  refine Arrow.ext (E := E.tensor F) (F := E.tensor G) fun x m => ?_
  have : F.top ≤ (P ⊓ Q).map (.comp .inl .inl) := fun x m => by
    obtain ⟨⟨y, a⟩, y', b⟩ := And.intro (f.total m) (g.total m)
    refine Fam.mem_map.2 ⟨join (join x (y + y')) (join y y'), Fam.mem_inf.2 ⟨?_, by simp [hQ]⟩, rfl⟩
    simp only [P, Fam.mem_inf, Fam.mem_comap, mem_graph]; exact ⟨⟨add_rel a b, a⟩, b⟩
  obtain ⟨z, n, rfl⟩ := Fam.mem_map.1 ((Fam.map_prod ..).ge (Fam.prod_mono Fam.map_id.ge this m))
  have k (f : F ⟶ G) {p} (l : P ≤ (graph f).comap p) := ((id_selects E).spans.mul (spans f)).rel _
    (Fam.prod_mono Fam.map_id.le ((Fam.gc p).l_le (inf_le_left.trans l)) ((Fam.map_prod ..).le (Fam.pull_mem _ n)))
  have e := Fam.pull_add_pull (p := .comp .inr .inl) (q := .comp .inr .inr) (r := .comp .inl .inr)
    (fun y m => by simpa [hQ, sub_eq_iff_eq_add', eq_comm] using (Fam.mem_inf.1 m).2) n
  exact ⟨pull (.prod .id (.comp .inl .inr)) z, k _ (inf_le_left.trans inf_le_left), e ▸ add_rel (k f (inf_le_left.trans inf_le_right)) (k g inf_le_right)⟩⟩

instance : PreservesFiniteColimits (tensorLeft E) := by
  suffices ∀ {F G : Obj L} (f : F ⟶ G), PreservesColimit (parallelPair f 0) (tensorLeft E) from Functor.preservesFiniteColimits_of_preservesCokernels _
  intro F G f
  let q : G ⟶ ⟨_, _, _, range_le f⟩ := incl (a := G.le) (le_range f) le_rfl
  have : Epi q := epi_iff.2 (le_sup_left.trans (range_incl ..).ge)
  have : Epi (mul (𝟙 E) q) := epi_iff.2 (by simp [range_mul])
  refine preservesColimit_of_preserves_colimit_cocone (isCokernel (g := q) ((ker_incl ..).trans (inf_eq_right.2 (range_le f))).symm)
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (isCokernel (f := mul (𝟙 E) f) (g := mul (𝟙 E) q) (SetLike.ext fun x => ?_)))
  have s : q.Selects .id := incl_selects (le_range f) le_rfl
  rw [((id_selects E).mul s).mem_ker, range_mul, range_of_epi, show (E.tensor G).bot = _ ⊔ _ from rfl, sup_left_comm,
    sup_eq_left.2 (Fam.prod_mono le_rfl (le_range f))]
  exact (and_iff_right_of_imp fun m => (E.tensor ⟨_, _, _, range_le f⟩).le m).symm

theorem left_exact (h : E.bot.Saturated E.top) : PreservesFiniteLimits (tensorLeft E) := by
  suffices (tensorLeft E).PreservesMonomorphisms from
    have := (tensorLeft E).preservesHomology_of_preservesMonos_and_cokernels; Functor.preservesFiniteLimits_of_preservesHomology _
  refine ⟨fun {F G} f _ => ?_⟩
  let k : (⟨_, _, _, le_range f⟩ : Obj L) ⟶ G := incl (b := G.le) le_rfl (range_le f)
  have e : range k = range f := (range_incl ..).trans (sup_eq_left.2 (le_range f))
  obtain ⟨u, a⟩ := exists_lift (k := k) ((ker_incl ..).trans_le inf_le_right) e.ge
  obtain ⟨v, b⟩ := exists_lift (mono_iff.1 ‹_›) e.le
  have : IsSplitMono u := ⟨v, by simp [← cancel_mono f, a, b]⟩
  have : Mono ((tensorLeft E).map k) := mono_iff.2 fun x m => by
    have s : k.Selects .id := incl_selects le_rfl (range_le f)
    obtain ⟨a, b⟩ := ((id_selects E).mul s).mem_ker.1 m
    obtain ⟨y, b, c⟩ := Fam.mem_sup.1 b
    exact Fam.mem_sup.2 ⟨y, h.flat (range_le f) (sub_sub_cancel x y ▸ sub_mem a (Fam.prod_mono le_rfl (le_range f) c)) b, c⟩
  rw [← a, Functor.map_comp]; infer_instance

end GaussianFoundations.Converse
end
end

-- CategoriesAndStructures/CategoryOfStructure/RanksDegreesTorsion.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits Statement Sheaf
open Shape (Map split)
variable {L : Lin} [World L] [Sheaves L] {s t u : Shape} {E F G : Obj L} (χ : Number L)

instance : Numbers (Obj L) where
  rank E := rnk.size E.top - rnk.size E.bot
  degree E := hgt.size E.bot - hgt.size E.top
  slopes E := total fun T => Law (E.bot.fib T) (E.top.fib T)

theorem rank_def (E : Obj L) : rank E = rnk.size E.top - rnk.size E.bot := rfl
theorem degree_def (E : Obj L) : degree E = hgt.size E.bot - hgt.size E.top := rfl

theorem size_split (R : Fam L u) (p : Map s u) (q : Map t u) (K : Fam L t) (i : ∀ z : Vec L u, pull p z = 0 → pull q z = 0 → z = 0)
    (h : ∀ y, y ∈ K ↔ ∃ z ∈ R, pull p z = 0 ∧ pull q z = y) : χ.size R = χ.size (R.map p) + χ.size K := by
  rw [← χ.size_exact p R, ← χ.size_exact q (R ⊓ _), show R ⊓ .comap p ⊥ ⊓ .comap q ⊥ = ⊥ from le_bot_iff.1 fun z => by simpa using fun _ => i z,
    show (R ⊓ .comap p ⊥).map q = K from SetLike.ext (by simp [h, Fam.mem_map, and_assoc])]
  simp [add_comm]

theorem eq_zero_of_pull (z : Vec L (s.sum t)) (a : pull .inl z = 0) (b : pull .inr z = 0) : z = 0 := by rw [← join_pull z, a, b, join_zero]

theorem size_range (f : E ⟶ F) : χ.size (range f) + χ.size (ker f) = χ.size E.top + χ.size F.bot := by
  rw [← (spans f).onto, ← map_graph, ← size_split χ _ .inl .inr _ eq_zero_of_pull, ← size_split χ _ .inr .inl _ fun z a b => eq_zero_of_pull z b a]
  · exact fun x => mem_ker.trans ⟨fun h => ⟨join x 0, by simpa⟩, fun ⟨z, m, a, b⟩ => by simpa [a, b] using m⟩
  · exact fun y => (f.null (zero_mem _)).symm.trans ⟨fun h => ⟨join 0 y, by simpa⟩, fun ⟨z, m, a, b⟩ => by simpa [a, b] using m⟩

@[simp] theorem ker_of_mono (f : E ⟶ F) [Mono f] : ker f = E.bot := (mono_iff.1 ‹_›).antisymm (le_ker f)

theorem size_modular (X Y : Fam L s) : rnk.size (X ⊔ Y) + rnk.size (X ⊓ Y) = rnk.size X + rnk.size Y ∧
    hgt.size (X ⊔ Y) + hgt.size (X ⊓ Y) = hgt.size X + hgt.size Y := by
  simp [Number.size_eq _ _ (le_refl s.bound), ← Finset.sum_add_distrib, ← mul_add, rk_sup_add_inf, height_sup_add_inf]

theorem size_prod (X : Fam L s) (Y : Fam L t) (B : ℕ → ℕ → ℝ) (h : ∀ T, χ.of ((X.prod Y).fib T) = ∑ d : Split T, B d.1.card d.2.card)
    (z : ∀ a b, X.fib (grade a) = ⊥ ∨ Y.fib (grade b) = ⊥ → B a b = 0) :
    χ.size (X.prod Y) = ∑ a ∈ .range s.bound, ∑ b ∈ .range t.bound, weight a * weight b * B a b := by
  simp only [Number.size, h]
  exact total_split B fun a b h => z a b (h.imp (fun h => X.fib_eq_bot (by simpa)) fun h => Y.fib_eq_bot (by simpa))

theorem rank_size_prod (X : Fam L s) (Y : Fam L t) : rnk.size (X.prod Y) = rnk.size X * rnk.size Y := by
  rw [size_prod rnk X Y fun a b => rnk.of (X.fib (grade a)) * rnk.of (Y.fib (grade b)), rnk.size_eq X le_rfl, rnk.size_eq Y le_rfl, Finset.sum_mul_sum]
  · congr! 2; ring
  · simp only [Number.of_grade]; simp [Fam.fib_prod, rk_product (X.apart Y _)]
  · rintro a b (h | h) <;> simp [h]

theorem hgt_size_prod (X : Fam L s) (Y : Fam L t) : hgt.size (X.prod Y) = hgt.size X * rnk.size Y + rnk.size X * hgt.size Y := by
  rw [size_prod hgt X Y fun a b => rnk.of (Y.fib (grade b)) * hgt.of (X.fib (grade a)) + rnk.of (X.fib (grade a)) * hgt.of (Y.fib (grade b))]
  · simp only [Number.size_eq _ X le_rfl, Number.size_eq _ Y le_rfl, Finset.sum_mul_sum, ← Finset.sum_add_distrib]; congr! 2; ring
  · simp only [Number.of_grade]; simp [Fam.fib_prod, height_product (X.apart Y _)]
  · rintro a b (h | h) <;> simp [h]

theorem numbers_tensor (h : E.bot.Saturated E.top) (F : Obj L) :
    rank (E.tensor F) = rank E * rank F ∧ degree (E.tensor F) = rank E * degree F + rank F * degree E := by
  have := size_modular (E.bot.prod F.top) (E.top.prod F.bot)
  rw [show E.bot.prod F.top ⊓ E.top.prod F.bot = E.bot.prod F.bot from le_antisymm (fun z m => h.flat F.le (Fam.mem_inf.1 m).2 (Fam.mem_inf.1 m).1)
    (le_inf (Fam.prod_mono le_rfl F.le) (Fam.prod_mono E.le le_rfl))] at this
  simp only [rank_def, degree_def, rank_size_prod, hgt_size_prod] at this ⊢; constructor <;> linarith

def sub (Y : Subobject E) : Fam L E.shape := range Y.arrow

theorem rank_sub (Y : Subobject E) : rank (Y : Obj L) = rnk.size (sub Y) - rnk.size E.bot := by
  rw [rank_def, sub, ← ker_of_mono Y.arrow]; linarith [size_range rnk Y.arrow]

theorem degree_sub (Y : Subobject E) : degree (Y : Obj L) = hgt.size E.bot - hgt.size (sub Y) := by
  rw [degree_def, sub, ← ker_of_mono Y.arrow]; linarith [size_range hgt Y.arrow]

theorem sub_le_iff {X Y : Subobject E} : sub X ≤ sub Y ↔ X ≤ Y :=
  ⟨fun l => (exists_lift (ker_of_mono _).le l).elim Subobject.le_of_comm, fun l => by rw [sub, ← Subobject.ofLE_arrow l]; exact range_comp_le _ _⟩

theorem sub_image (f : F ⟶ E) : sub (imageSubobject f) = range f := by
  rw [sub, ← range_epi_comp (factorThruImageSubobject f), imageSubobject_arrow_comp]

theorem exists_subobject {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ Y : Subobject E, sub Y = X :=
  let ⟨_, k, _, e⟩ := exists_sub_of_le a b; ⟨_, (sub_image k).trans e⟩

def torsion (E : Obj L) : Fam L E.shape := E.top ⊓ ⟨fun T => sheaf (sat (E.bot.fib T)), fun h => by simp [E.bot.fib_move h, sheaf_reindex]⟩

theorem le_torsion (E : Obj L) : E.bot ≤ torsion E := le_inf E.le (Fam.le_iff.2 fun _ => le_sheaf_sat _)

theorem size_eq_iff {X Y : Fam L s} (l : X ≤ Y) : rnk.size Y = rnk.size X ↔ ∀ T, sat (Y.fib T) ≤ sat (X.fib T) :=
  have m T := rk_mono (sat.mono (Fam.le_iff.1 l T))
  ⟨fun e T => (sat_eq_of_rk_le (Fam.le_iff.1 l T) (rnk.le_of_size_le m e.le T)).ge,
    fun h => (rnk.size_mono fun T => rk_mono (h T)).antisymm (rnk.size_mono m)⟩

theorem rank_eq_zero (Y : Subobject E) : rank (Y : Obj L) = 0 ↔ sub Y ≤ torsion E := by
  rw [rank_sub, sub_eq_zero, sub, size_eq_iff (le_range _), torsion, le_inf_iff, and_iff_right (range_le _), Fam.le_iff]; simp [le_sheaf_iff]

theorem length_pos (r : rank E = 0) (n : ¬IsZero E) : 0 < degree E := by
  have s := (size_eq_iff E.le).1 (sub_eq_zero.1 r)
  have l := Fam.le_iff.1 E.le
  contrapose! n
  exact (IsZero.iff_id_eq_zero _).2 <| eq_zero_iff.2 <| (range_le _).trans <| Fam.le_iff.2 fun T =>
    (eq_of_le (l T) (s T) (hgt.le_of_size_le (fun T => height_anti (l T) (s T)) (sub_nonpos.1 n) T)).ge

theorem bundle_iff : IsBundle E ↔ E.bot.Saturated E.top := by
  have b : sub (⊥ : Subobject E) = E.bot := (eq_zero_iff.1 Subobject.bot_arrow).antisymm (le_range _)
  obtain ⟨Y, e⟩ := exists_subobject (le_torsion E) inf_le_left
  simp only [IsBundle, rank_eq_zero, ← le_bot_iff, ← sub_le_iff, b]
  exact ⟨fun h T => congrArg (·.fib T) ((e ▸ h Y e.le).antisymm (le_torsion E)), fun h Y l => l.trans (Fam.ext_fib (X := torsion E) (Y := E.bot) h).le⟩

theorem fib_tensor (E F : Obj L) (T) : (E.tensor F).bot.fib T =
    (Lin.Sub.sigma fun d : Split T => Sheaves.product (E.bot.fib d.1) (F.top.fib d.2) ⊔ Sheaves.product (E.top.fib d.1) (F.bot.fib d.2)).reindex split := by
  rw [Lin.Sub.sigma_sup, Lin.Sub.reindex_sup]; rfl

theorem saturated_tensor (h : E.bot.Saturated E.top) (k : F.bot.Saturated F.top) : (E.tensor F).bot.Saturated (E.tensor F).top := fun T => by
  rw [fib_tensor, Fam.fib_prod, Lax.map_reindex, sheaf_reindex _ (isBundle_sat _), Lax.map_sigma, sheaf_sigma fun _ => isBundle_sat _,
    ← Lin.Sub.reindex_inf, ← Lin.Sub.sigma_inf]
  congr 2; ext1 d
  exact saturated_quotProduct (Fam.lies ..) (Fam.lies ..) (Fam.lies_compl _ d) (Fam.lies_compl _ d) (h _) (k _)

end GaussianFoundations.Converse
end
end

-- CategoriesAndStructures/CategoryOfStructure/Axioms.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits Statement Sheaf MeasureTheory Equiv
open Shape (Map split)
open scoped NNReal
variable {L : Lin} [World L] [Sheaves L] {s : Shape} {E F : Obj L} {T : Grade} {α β : Type}

theorem sum_conv_sum (s : Finset α) (t : Finset β) (μ : α → Measure ℝ) (ν : β → Measure ℝ) [∀ a, IsFiniteMeasure (μ a)] [∀ b, IsFiniteMeasure (ν b)] :
    (∑ a ∈ s, μ a) ∗ ∑ b ∈ t, ν b = ∑ a ∈ s, ∑ b ∈ t, μ a ∗ ν b := by
  have e a : μ a ∗ ∑ b ∈ t, ν b = ∑ b ∈ t, μ a ∗ ν b := by induction t using Finset.cons_induction <;> simp [Measure.conv_add, *]
  induction s using Finset.cons_induction <;> simp [Measure.add_conv, *]

abbrev law (E : Obj L) (T : Grade) : Measure ℝ := Law (E.bot.fib T) (E.top.fib T)

theorem law_eq_zero (h : E.shape.bound ≤ T.card) : law E T = 0 :=
  Measure.measure_univ_eq_zero.1 <| (measureReal_eq_zero_iff).1 <| (Law_univ (Fam.le_iff.1 E.le T)).trans (by simp [Fam.fib_eq_bot _ h])

theorem slopes_eq (E : Obj L) : Numbers.slopes E = ∑ n ∈ .range E.shape.bound, weight n • law E (grade n) := total_eq fun _ => law_eq_zero

theorem integral_slopes {f : ℝ → ℝ} (h : ∀ T, Integrable f (law E T)) :
    ∫ x, f x ∂Numbers.slopes E = ∑ n ∈ .range E.shape.bound, weight n * ∫ x, f x ∂law E (grade n) := by
  rw [slopes_eq, integral_finsetSum_measure fun _ _ => (h _).smul_measure_nnreal]; simp [NNReal.smul_def]

theorem slopes_mass (E : Obj L) : Numbers.slopes E .univ = .ofReal (rank E) := by
  have : IsFiniteMeasure (Numbers.slopes E) := by rw [slopes_eq]; infer_instance
  rw [← ofReal_measureReal, rank_def, rnk.size_eq _ le_rfl, rnk.size_eq _ le_rfl]; congr 1
  simpa [Law_univ (Fam.le_iff.1 E.le _), mul_sub] using integral_slopes (E := E) fun _ => integrable_const 1

section
variable (h : E.bot.Saturated E.top)
include h

theorem slopes_moment : Integrable id (Numbers.slopes E) ∧ ∫ x, x ∂Numbers.slopes E = degree E := by
  refine ⟨slopes_eq E ▸ integrable_finsetSum_measure.2 fun _ _ => (integrable_Law (h _)).smul_measure_nnreal, ?_⟩
  rw [integral_slopes fun T => integrable_Law (h T), degree_def, hgt.size_eq _ le_rfl, hgt.size_eq _ le_rfl]
  simp [integral_Law (h _), mul_sub]

theorem slopes_max (w : ℝ) :
    IsGreatest (.range fun Y : Subobject E => degree (Y : Obj L) + w * rank (Y : Obj L)) (∫ x, max (x + w) 0 ∂Numbers.slopes E) := by
  have l := Fam.le_iff.1 E.le
  have e (Y : Subobject E) : degree (Y : Obj L) + w * rank (Y : Obj L) = ∑ n ∈ .range E.shape.bound, weight n * (height (E.bot.fib (grade n)) -
      height ((sub Y).fib (grade n)) + w * (rk (sat ((sub Y).fib (grade n))) - rk (sat (E.bot.fib (grade n))))) := by
    simp [rank_sub, degree_sub, Number.size_eq _ _ (le_refl E.shape.bound), mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm w]
  rw [integral_slopes (f := fun x => max (x + w) 0) fun T => ((integrable_Law (h T)).add (integrable_const w)).pos_part]
  simp only [← H0_eq_integral (h _), e]
  refine ⟨?_, Set.forall_mem_range.2 fun Y => Finset.sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (le_H0 (Fam.le_iff.1 (le_range _) _) (Fam.le_iff.1 (range_le _) _) w) (weight n).2⟩
  obtain ⟨Y, k⟩ := exists_subobject (E := E) (X := ⟨fun T => Step (E.bot.fib T) (E.top.fib T) (-w), fun k => by
    rw [move_Step]
    exact Lin.Sub.map_le_iff.1 (map_Step_le _ (l _) ((move _).mono (l _)) (Lin.Sub.map_le_iff.2 (E.bot.le_move k)) (Lin.Sub.map_le_iff.2 (E.top.le_move k)) _)⟩)
    (Fam.le_iff.2 fun T => le_Step (l T) _) (Fam.le_iff.2 fun T => Step_le (l T) _)
  exact ⟨Y, Finset.sum_congr rfl fun n _ => congrArg _ (by simpa [k] using (H0_Step (l (grade n)) (-w)).symm)⟩

theorem law_grade (T : Grade) : law E (grade T.card) = law E T := by
  obtain ⟨g, e⟩ := Grade.exists_move (card_grade T.card)
  refine HarderNarasimhanLattice.measure_ext_of_integral_posPart_add (integrable_Law (h _)) (integrable_Law (h _)) fun w => ?_
  rw [← H0_eq_integral (h _), ← H0_eq_integral (h _), E.bot.fib_move e, E.top.fib_move e, H0_reindex _ ((move g).mono (Fam.le_iff.1 E.le _)), H0_move]

theorem slopes_tensor (k : F.bot.Saturated F.top) : Numbers.slopes (E.tensor F) = Numbers.slopes E ∗ Numbers.slopes F := by
  have e T : law (E.tensor F) T = ∑ d : Split T, law E (grade d.1.card) ∗ law F (grade d.2.card) := by
    have s (d : Split T) := saturated_quotProduct (Fam.lies ..) (Fam.lies ..) (Fam.lies_compl _ d) (Fam.lies_compl _ d) (h _) (k _)
    have a (d : Split T) := Law_quotProduct (Fam.lies ..) (Fam.lies ..) (Fam.lies_compl _ d) (Fam.lies_compl _ d) (h _) (k _)
    simp only [law_grade h, law_grade k, ← a]
    refine HarderNarasimhanLattice.measure_ext_of_integral_posPart_add (integrable_Law (saturated_tensor h k T)) (integrable_finsetSum_measure.2 fun d _ => integrable_Law (s d)) fun w => ?_
    rw [← H0_eq_integral (saturated_tensor h k T), fib_tensor, Fam.fib_prod, H0_reindex _ (Lin.Sub.sigma_mono fun d => le_of_saturated (s d)),
      H0_sigma fun d => le_of_saturated (s d),
      integral_finsetSum_measure (f := fun x => max (x + w) 0) fun d _ => ((integrable_Law (s d)).add (integrable_const w)).pos_part]
    exact Finset.sum_congr rfl fun d _ => H0_eq_integral (s d) w
  refine (congrArg total (funext e)).trans ?_
  rw [slopes_eq, slopes_eq, sum_conv_sum, total_split (M := E.shape.bound) (N := F.shape.bound) fun a b => law E (grade a) ∗ law F (grade b)]
  · simp only [mul_smul, ENNReal.smul_def, Measure.conv_smul_left]; simp only [Measure.conv_smul_right]
  · rintro a b (l | l) <;> simp [law_eq_zero (l.trans (card_grade _).ge)]

end

theorem saturated_bot (X : Fam L s) : Fam.Saturated ⊥ X := fun T => by simp

theorem isConstant {X : Fam L s} (h : hgt.size X = 0) : IsConstant (⟨s, ⊥, X, bot_le⟩ : Obj L) := by
  obtain ⟨i, e⟩ := slopes_moment (E := ⟨s, ⊥, X, bot_le⟩) (saturated_bot X)
  obtain ⟨Y, k⟩ := (slopes_max (E := ⟨s, ⊥, X, bot_le⟩) (saturated_bot X) 0).1
  simp only [zero_mul, add_zero] at k
  exact ⟨bundle_iff.2 (saturated_bot X), Bridge.ae_zero i (by simp [e, degree_def, h]) (by rw [← k, degree_sub, sub_nonpos]; exact hgt.size_mono (by simp))⟩

theorem size_unit (χ : Number L) (X : Fam L .unit) : χ.size X = χ.of (X.fib (grade 0)) := by simp [χ.size_eq X le_rfl, Shape.bound, weight]

instance : Unique (Shape.unit.Fib (grade 0)) := ⟨⟨(), (Multiset.card_eq_zero.1 (card_grade 0)).symm⟩, fun _ => rfl⟩

def single (b : Block) : Grade := ⟨{b}, by simp, by simp⟩

instance (b : Block) : Unique (Shape.block.Fib (single b)) := ⟨⟨b, rfl⟩, fun i => Subtype.ext (Multiset.singleton_inj.1 i.2)⟩

def Fam.at (X : Fam L .block) (b : Block) : L.Sheaf Unit := (X.fib (single b)).reindex (.ofUnique _ _)

theorem size_block (χ : Number L) (b : Block) (X : Fam L .block) : χ.size X = χ.of (X.at b) := by
  have : X.fib (grade 0) = ⊥ := le_bot_iff.1 fun _ _ => funext fun i => by simpa using (congrArg Multiset.card i.2).trans (card_grade 0)
  rw [Fam.at, ← move_one (X.fib _), χ.move, ← χ.of_grade, χ.size_eq X le_rfl]
  simp [Shape.bound, Finset.sum_range_succ, weight, this]; rfl

theorem exists_block {S : Set Site} (h : S.Countable) : ∃ b : Block, S ⊆ .range b := by
  let u := Infinite.natEmbedding Site
  have := (h.union (Set.countable_range u)).to_subtype
  have := ((Set.infinite_range_of_injective u.injective).mono (Set.subset_union_right (s := S))).to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ↥(S ∪ .range u)) := inferInstance
  exact ⟨e.toEmbedding.trans (.subtype _), fun x m => ⟨e.symm ⟨x, .inl m⟩, by simp⟩⟩

theorem exists_at {b : Block} {I : L.Sheaf Unit} (h : Lies (.range b) I) : ∃ X : Fam L .block, X.at b = I := by
  have (a : Block) : ∃ g : Perm Site, ∀ n, g (b n) = a n := Site.exists_perm (by simp)
  choose g e using this
  refine ⟨⟨fun T => box fun i => move (g i.1) I, fun {k T T'} l x m => ?_⟩, ?_⟩
  · rw [Hom.map_box, Lin.Sub.mem_reindex, mem_box]; intro i
    rw [← move_mul, Lies.congr h (h := g (k • i.1)) (by simp [e, Function.Embedding.smul_apply])]; exact mem_box.1 m (Shape.shift l i)
  · apply GaussianFoundations.Lin.Sub.ext; intro x
    rw [Fam.at, Lin.Sub.mem_reindex, mem_box, Unique.forall_iff]
    exact SetLike.ext_iff.1 (Lies.fixed h (g := g b) (by simp [e])) x

theorem exists_constant {r : ℝ} (p : 0 ≤ r) : ∃ (s : Shape) (X : Fam L s), hgt.size X = 0 ∧ rnk.size X = r := by
  obtain ⟨n, l⟩ := exists_nat_gt r
  induction n generalizing r with
  | zero => simp [p.not_gt] at l
  | succ n h =>
    obtain k | k := le_total r 1
    · have : (Neutral : Class L).Ample := ⟨⟨closed_neutral, fun g _ => (neutral_perm g).2⟩, World.exists_packing⟩
      obtain ⟨Q, n, -, e⟩ := this.exists_rk Set.countable_empty p k
      obtain ⟨S, c, o⟩ := exists_lies (sheaf Q)
      obtain ⟨b, l⟩ := exists_block c
      obtain ⟨X, k⟩ := exists_at (Lies.mono o l)
      exact ⟨_, X, by simp [size_block _ b, k, height_neutral n], by simp [size_block _ b, k, sat_sheaf n.1, e]⟩
    · obtain ⟨s, X, a, b⟩ := h (sub_nonneg.2 k) (by push_cast at l; linarith)
      have e χ := size_split χ (X.comap (.inl (t := .unit))) .inl .inr ⊤ eq_zero_of_pull fun y => iff_of_true Fam.mem_top ⟨join 0 y, by simp⟩
      rw [((Fam.gc _).l_u_le X).antisymm fun x m => Fam.mem_map.2 ⟨join x 0, by simpa⟩] at e
      exact ⟨_, _, (e _).trans (by simp [a, size_unit]), (e _).trans (by simp [b, size_unit, -Shape.supp])⟩

instance : Rules (Obj L) where
  rank_nonneg E := sub_nonneg.2 (rnk.size_mono fun T => rk_mono (sat.mono (Fam.le_iff.1 E.le T)))
  rank_add {S} h := by
    have := h.mono_f; have := h.epi_g; have a := size_range rnk S.f; have b := size_range rnk S.g
    simp only [rank_def, range_eq_ker h, ker_of_mono, range_of_epi] at a b ⊢; linarith
  degree_add {S} h := by
    have := h.mono_f; have := h.epi_g; have a := size_range hgt S.f; have b := size_range hgt S.g
    simp only [degree_def, range_eq_ker h, ker_of_mono, range_of_epi] at a b ⊢; linarith
  length_pos := length_pos
  exists_torsion E := (exists_subobject (le_torsion E) inf_le_left).imp fun Y (e : sub Y = torsion E) =>
    ⟨(rank_eq_zero Y).2 e.le, fun X h => sub_le_iff.1 (e ▸ (rank_eq_zero X).1 h)⟩
  right_exact _ := inferInstance
  left_exact h := left_exact (bundle_iff.1 h)
  bundle_unit := bundle_iff.2 (saturated_bot _)
  bundle_tensor h k := bundle_iff.2 (saturated_tensor (bundle_iff.1 h) (bundle_iff.1 k))
  rank_tensor F h := (numbers_tensor (bundle_iff.1 h) F).1
  degree_tensor F h := (numbers_tensor (bundle_iff.1 h) F).2
  slopes_mass _ := slopes_mass _
  slopes_moment h := slopes_moment (bundle_iff.1 h)
  slopes_max w h := slopes_max (bundle_iff.1 h) w
  slopes_tensor h k := slopes_tensor (bundle_iff.1 h) (bundle_iff.1 k)
  exists_constant p := let ⟨_, _, h, r⟩ := exists_constant (L := L) p; ⟨_, isConstant h, by simp [rank_def, r]⟩

end GaussianFoundations.Converse
end
end

-- CategoriesAndStructures/CategoryOfStructure/Code.lean
section
noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits MonoidalCategory Statement Sheaf
variable {L : Lin} [World L] [Sheaves L] {s t : Shape} {P : Type} {V V' : L.Div}

def subIso : Subobject (free L s) ≃o Fam L s :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff sub fun _ _ => sub_le_iff) fun _ => exists_subobject (E := free L s) bot_le le_top

def subobject (X : Fam L s) : Subobject (free L s) := subIso.symm X

@[simp] theorem sub_subobject (X : Fam L s) : sub (subobject X) = X := subIso.apply_symm_apply X
theorem sub_sup (X Y : Subobject (free L s)) : sub (X ⊔ Y) = sub X ⊔ sub Y := (subIso (L := L) (s := s)).map_sup X Y
theorem sub_inf (X Y : Subobject (free L s)) : sub (X ⊓ Y) = sub X ⊓ sub Y := (subIso (L := L) (s := s)).map_inf X Y
theorem sub_top : sub (⊤ : Subobject (free L s)) = ⊤ := (subIso (L := L) (s := s)).map_top

theorem sub_twist (I : Subobject (free L .unit)) (Y : Subobject (free L s)) : sub (twist I Y) = ((sub I).prod (sub Y)).map .unit := by
  have h := (spans I.arrow).mul (spans Y.arrow)
  refine (sub_image _).trans ((Spans.range_eq (f := mul I.arrow Y.arrow ≫ (unitor _).hom) (q := .comp (.prod .inr .inr) .unit)
    ⟨fun z m => ⟨_, h.rel z m, unitor_selects _ _ (Arrow.mem _ (h.rel z m)).2⟩, h.onto⟩).trans ?_)
  rw [sub, sub, ← map_graph, ← map_graph, ← Fam.map_prod, sup_bot_eq]; exact SetLike.ext (by simp [Fam.mem_map])

def tw (s : Shape) (V : L.Div) : Fam L s := ⟨fun _ => (ideal V).pow _, by simp⟩

theorem tw_zero : tw s (0 : L.Div) = ⊤ := Fam.ext_fib (by simp [tw])

theorem tw_add (h : 0 ≤ V) (k : 0 ≤ V') : ((tw .unit V).prod (tw s V')).map .unit = tw s (V + V') := by
  rw [← Fam.map_unit (X := tw s (V + V'))]; congr 1
  refine Fam.ext_fib fun T => ?_
  rw [Fam.fib_prod, Fam.fib_prod]; congr 2; ext1 d
  simp only [tw, Fam.fib_top, ← Sheaf.smul_top, ideal_add h k, mul_smul, smul_product]; simp only [product_smul]

def twists (δ : PrimeDivisors L P) : Twists (Obj L) P :=
  have n p {Δ : ℝ} (h : 0 < Δ) : 0 ≤ Δ • δ.div p := fun q => mul_nonneg h.le (δ.div_nonneg p q)
  { O p Δ := subobject (tw .unit (Δ • δ.div p))
    length p Δ h := by
      let Y := subobject (tw .unit (Δ • δ.div p))
      have e : (ShortComplex.mk _ _ (cokernel.condition Y.arrow)).ShortExact := { exact := ShortComplex.exact_cokernel _ }
      refine ⟨(sub_eq_of_eq_add' (Rules.rank_add e)).symm.trans ?_, (sub_eq_of_eq_add' (Rules.degree_add e)).symm.trans ?_⟩
      · rw [rank_sub Y, sub_subobject]; simp [rank_def, size_unit, tw]
      · rw [degree_sub Y, sub_subobject]; simp [degree_def, size_unit, tw, height_ideal (n p h), δ.divisorDegree_div, -Shape.supp]
    add p _ _ h k := subIso.injective <| (sub_twist _ _).trans <| by
      rw [sub_subobject, sub_subobject, tw_add (n p h) (n p k), ← add_smul]; exact (sub_subobject _).symm
    sup {p q Δ Δ'} e h k := subIso.injective <| (sub_sup _ _).trans <| .trans (Fam.ext_fib fun T => by
      have : Δ • δ.div p ⊓ Δ' • δ.div q = 0 := Subtype.ext <| funext fun x => by
        have : min ((δ.div p).1 x) ((δ.div q).1 x) = 0 := congrArg (·.1 x) (δ.div_inf e)
        change min (Δ * _) (Δ' * _) = 0
        obtain e | e := min_eq_iff.1 this <;> simp_all
      simp [tw, ← Lin.Sub.pow_sup, ← ideal_inf (n p h) (n q k), this]) sub_top.symm }

variable {b : Block} {X Y : Subobject (free L .block)} {A B : L.Sub Unit}

theorem at_sup (X Y : Fam L .block) : (X ⊔ Y).at b = X.at b ⊔ Y.at b := Lin.Sub.reindex_sup ..
theorem at_inf (X Y : Fam L .block) : (X ⊓ Y).at b = X.at b ⊓ Y.at b := rfl

theorem distance_eq (δ : PrimeDivisors L P) (hA : Bdl A) (hB : Bdl B) (x : (sub X).at b = sheaf A) (y : (sub Y).at b = sheaf B) :
    distance X Y = dist A B ∧ ∀ p {Δ}, 0 < Δ → (twists δ).distance p Δ X Y = distAt (Δ • δ.div p) A B := by
  refine ⟨?_, fun p Δ h => ?_⟩
  · simp [distance, rank_sub, size_block _ b, sub_sup, sub_inf, at_sup, at_inf, x, y, hA, hB, dist_eq_rk]
  have n : 0 ≤ Δ • δ.div p := fun q => mul_nonneg h.le (δ.div_nonneg p q)
  have t : (sub (twist ((twists δ).O p Δ) (⊤ : Subobject (free L .block)))).at b = ideal (Δ • δ.div p) := by
    refine (congrArg (Fam.at · b) (sub_twist (subobject _) _)).trans ?_
    rw [sub_subobject, sub_top, ← tw_zero, tw_add n le_rfl]; simp [Fam.at, tw]
  rw [distAt, lenAt_eq_len n _ (Bdl.prod hA hB), sheaf_prod hA hB, ← Lin.Sub.sup_eq_map]
  have e {A : L.Sub Unit} (a : Bdl A) := height_inf_ideal n a
  simp only [Twists.distance, degree_sub, size_block _ b, sub_sup, sub_inf, at_sup, at_inf, x, y, t, len, of_eq_height, Lin.Sub.pow_unit, map_smul,
    δ.divisorDegree_div, smul_eq_mul, mul_one] at e ⊢
  generalize ideal (Δ • δ.div p) = I at e
  have := height_sup_add_inf (sheaf A ⊔ I) (sheaf B ⊔ I)
  rw [← sup_sup_distrib_right] at this ⊢
  field_simp; linarith [e hA, e hB, height_sheaf hA, height_sheaf hB, height_sup_add_inf (sheaf A) I, height_sup_add_inf (sheaf B) I]

theorem exists_code {Z : Flow} {π : Primes Z} (c : Code L π) : ∃ (τ : Twists (Obj L) π.P) (W : Obj L) (A : Z → Subobject W),
    IsCode π τ A ∧ (c.Lipschitz → IsLipschitz π τ A) ∧ (c.Faithful → IsFaithful A) := by
  obtain ⟨S, s, o⟩ := exists_on_of_continuous c.uniformContinuous.continuous
  obtain ⟨b, l⟩ := exists_block s
  have ex z : ∃ X : Subobject (free L .block), (sub X).at b = sheaf (c.A z) :=
    (exists_at (lies_sheaf (On.mono (o z) l))).elim fun X e => ⟨subobject X, by rwa [sub_subobject]⟩
  choose A e using ex
  have k z z' := distance_eq c.toPrimeDivisors (c.bdl z) (c.bdl z') (e z) (e z')
  have inj {z z'} (h : A z = A z') : c.A z = c.A z' := (sheaf_inj (c.bdl z) (c.bdl z')).1 (by rw [← e, ← e, h])
  have d {a : ℝ} (pos : 0 < a) p z z' := (k z' z).2 p (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))
  refine ⟨twists c.toPrimeDivisors, _, A, ⟨isConstant (by simp [size_block _ b, Fam.at]), by simp [rank_def, size_block _ b, Fam.at],
    fun z => ?_, ?_, ?_, fun ε p => (c.congruent ε p).imp fun a k => by simpa only [d k.1] using k, c.exists_ne.imp fun _ => .imp fun _ => mt inj⟩,
    .imp fun _ k a p => by simpa only [d p] using k a p, fun k u p e => k u p fun z => inj (e z)⟩
  · refine (Bridge.isQuot_ofSubobject_cokernel _).bundle_iff.2 ⟨le_top, Bridge.auxiliaryTransform.surjective.forall.2 fun Y l _ => ?_⟩
    have l : (sub (A z)).at b ≤ (sub Y).at b := Lin.Sub.reindex_mono (Fam.le_iff.1 (sub_le_iff.2 (Bridge.auxiliaryTransform.le_iff_le.1 l)) _)
    simp only [Bridge.size_ofSubobject, rank_sub, degree_sub, size_block _ b, sub_left_inj]
    intro r
    rw [l.antisymm (e z ▸ le_sheaf (c.bdl z) (by rw [← sat_eq_of_rk_le l r.le, e, sat_sheaf (c.bdl z)]))]
  · simpa only [(k _ _).1] using Metric.uniformContinuous_iff.1 c.uniformContinuous
  · simpa [Statement.height, degree_sub, size_block _ b (sub (A _)), e, c.bdl] using c.ht_le

end GaussianFoundations.Converse
end
end

-- Zeros/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Sheaf Subgroup
open scoped ContDiff
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

structure Flow.HasLength (H : Subgroup Z) (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  mem : ∃ u ∈ H, Z.pos u = ℓ
  dvd : ∀ u ∈ H, ∃ n : ℤ, Z.pos u = n * ℓ

theorem Flow.hasLength_zpowers {u : Z} (p : 0 < Z.pos u) : Z.HasLength (zpowers u) (Z.pos u) :=
  ⟨p, ⟨u, mem_zpowers u, rfl⟩, forall_mem_zpowers.2 fun n => ⟨n, Z.pos_zpow u n⟩⟩

variable (c : Curve L Z) [MovingDivisors c] [Graphs c] [GraphBoxes c]

structure Curve.Arithmetic : Prop where
  box : ∃ C : ℝ, ∀ a b, 0 ≤ a → 0 ≤ b → a < 1 → C * b < (1 - a) ^ 2 → GraphBoxes.ℓ c 1 a b = 0
  primes : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (v : L.Place) (ℓ : ℝ) (k : ℕ), Z.HasLength (c.stab v) ℓ ∧ Real.log p = k * ℓ

structure Curve.Zeros : Prop where
  binomial {a b : ℝ} : 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ c (a + b) a b = 0
  prime {F : Lin} [Tensor F] (x : c.Valued F) {ℓ} : Z.HasLength (c.periods x) ℓ → ∃ p : ℕ, p.Prime ∧ ℓ = Real.log p
  orbit (v v' : c.Periodic) : Z.pos v.period = Z.pos v'.period → v ≈ v'
  meet {F : Lin} [Tensor F] (x x' : c.Valued F) {ℓ} : (∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x X = x' X) →
    Z.HasLength (c.periods x) ℓ → Z.HasLength (c.periods x') ℓ → ∃ s s', c.Meet x s x' s'
  euler {N : ℕ} {θ : ℕ → Z} : (∀ p : ℕ, p.Prime → N ≤ p → Z.pos (θ p) = Real.log p ∧ ∃ v, c.stab v = zpowers (θ p)) →
    GaussianFoundations.Zeros.EulerProducts N θ
  crossing {ψ ψ' : ℝ → ℝ} {k : ℕ} : ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψ' → HasCompactSupport ψ → HasCompactSupport ψ' → 0 ≤ ψ → 0 ≤ ψ' →
    (∀ x ∈ tsupport ψ, ∀ y ∈ tsupport ψ', x < y) → (∫ σ, ψ σ) + ∫ σ, ψ' σ < k → Bdl (c.K k (ψ ∘ Z.pos)) ∧ Bdl (c.K k (ψ' ∘ Z.pos)) ∧
    len ⊤ (sheaf (c.K k (ψ ∘ Z.pos)) ⊔ sheaf (c.K k (ψ' ∘ Z.pos))) = ∫ ξ, (∫ σ, Real.exp σ * ψ σ * ψ' (σ + ξ)) ∂GaussianFoundations.Zeros.primeMeasure

class HasZeros : Prop where
  out : c.Arithmetic → c.Zeros

variable {c} in
theorem Curve.Arithmetic.zeros [HasZeros c] (h : c.Arithmetic) : c.Zeros := HasZeros.out h

end GaussianFoundations
end
end

