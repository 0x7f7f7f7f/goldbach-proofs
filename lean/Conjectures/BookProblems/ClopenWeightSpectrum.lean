import Mathlib
import Conjectures.BookProblems.BookProblem461

/-
Weight spectra, clopen reflection and the ground-set reading of Problem 419.

An original formal synthesis of Questions 419 and 461 in Open Problems in
Topology II. Statements follow The Formal Conjectures Authors, Chapters
20 and 25, Apache-2.0, as transcribed on Goldbach. The fixed-size reading
of the Kurepa family question is different. No claim to resolve it is made.

The finite-aleph construction is after Juhász, Nagy and Weiss (1979).
Compare I. Juhász, Good, Splendid, and Jakovlev, and Soukup and Soukup,
arXiv:1705.06195, Section 13. We use a recursion with fixed point sets
and stable neighborhood filters.
For the trace calculus and clopen reflection theme see Peter Nyikos,
Generalized Kurepa and MAD Families and Topology, Lemmas 1.1 and 3.8,
Theorems 1.2 and 4.9, https://people.math.sc.edu/nyikos/Ku.pdf .
Here reflection uses local metrizability and an upper bound by weight,
and controls prescribed sets even at the resulting larger cardinal.
Atlas results and the family correspondence are used through the public module
from https://www.goldbach.tech/api/v1/tasks/L-book-problems-book-problem-461 .
-/

noncomputable section

open Set Filter Topology Cardinal

namespace SplendidFinite

variable {α : Type}

/-- A topology being built on a subset of a fixed type. -/
structure Stage (α : Type) where
  pts : Set α
  N : α → Filter α

namespace Stage

variable {F G J : Stage α} {A B C : Set α} {x : α}

def cl (F : Stage α) (A : Set α) : Set α :=
  {x | x ∈ F.pts ∧ Aᶜ ∉ F.N x}

structure Clopen (F : Stage α) (A : Set α) : Prop where
  sub : A ⊆ F.pts
  inside : ∀ ⦃x⦄, x ∈ A → A ∈ F.N x
  outside : ∀ ⦃x⦄, x ∈ F.pts → x ∉ A → Aᶜ ∈ F.N x

def Compact (F : Stage α) (A : Set α) : Prop :=
  ∀ u : Ultrafilter α, A ∈ u → ∃ x ∈ A, (u : Filter α) ≤ F.N x

structure Block (F : Stage α) (A : Set α) : Prop extends F.Clopen A where
  small : A.Countable
  compact : F.Compact A

structure Good (F : Stage α) : Prop where
  point : ∀ ⦃x⦄, x ∈ F.pts → pure x ≤ F.N x
  sep : ∀ ⦃x⦄, x ∈ F.pts → ∀ ⦃y⦄, x ≠ y → ({y} : Set α)ᶜ ∈ F.N x
  basis : ∀ ⦃x⦄, x ∈ F.pts → ∀ ⦃s⦄, s ∈ F.N x → ∃ b, F.Block b ∧ x ∈ b ∧ b ⊆ s
  fair : ∀ s : Set α, s.Countable → (F.cl s).Countable

structure Ext (F G : Stage α) : Prop where
  sub : F.pts ⊆ G.pts
  eq : ∀ ⦃x⦄, x ∈ F.pts → G.N x = F.N x
  keep : ∀ ⦃b⦄, F.Block b → G.Block b

def Covered (F : Stage α) (A : Set α) : Prop :=
  ∀ s : Set α, s ⊆ A → s.Countable → ∃ b, F.Block b ∧ s ⊆ b

theorem Ext.refl (F : Stage α) : F.Ext F := ⟨Subset.rfl, fun _ _ => rfl, fun _ h => h⟩

theorem Ext.trans (h : F.Ext G) (k : G.Ext J) : F.Ext J :=
  ⟨h.sub.trans k.sub, fun _ hx => (k.eq (h.sub hx)).trans (h.eq hx), fun _ b => k.keep (h.keep b)⟩

theorem Ext.covered (h : F.Ext G) (c : F.Covered A) : G.Covered A := by
  intro s hs sc
  obtain ⟨b,hb,sb⟩ := c s hs sc
  exact ⟨b,h.keep hb,sb⟩

theorem Good.active (h : F.Good) (hx : x ∈ F.pts) : F.pts ∈ F.N x := by
  obtain ⟨b,hb,xb,_⟩ := h.basis hx univ_mem
  exact mem_of_superset (hb.inside xb) hb.sub

theorem Clopen.inter (a : F.Clopen A) (b : F.Clopen B) : F.Clopen (A ∩ B) where
  sub := fun _ h => a.sub h.1
  inside := fun _ h => inter_mem (a.inside h.1) (b.inside h.2)
  outside := by
    intro x hx h
    by_cases ha : x ∈ A
    · exact mem_of_superset (b.outside hx (fun hb => h ⟨ha,hb⟩)) fun _ hy hab => hy hab.2
    · exact mem_of_superset (a.outside hx ha) fun _ hy hab => hy hab.1

theorem Block.empty (F : Stage α) : F.Block ∅ where
  sub := empty_subset _
  inside := by simp
  outside := by simp
  small := countable_empty
  compact := by
    intro u hu
    exact (Filter.nonempty_of_mem (Ultrafilter.mem_coe.mpr hu)).elim fun _ h => h.elim

theorem Block.union (a : F.Block A) (b : F.Block B) : F.Block (A ∪ B) where
  sub := union_subset a.sub b.sub
  inside := by
    rintro x (h | h)
    · exact mem_of_superset (a.inside h) subset_union_left
    · exact mem_of_superset (b.inside h) subset_union_right
  outside := by
    intro x hx h
    rw [compl_union]
    exact inter_mem (a.outside hx fun ha => h (.inl ha)) (b.outside hx fun hb => h (.inr hb))
  small := a.small.union b.small
  compact := by
    intro u hu
    rcases Ultrafilter.union_mem_iff.mp hu with h|h
    · obtain ⟨x,hx,k⟩ := a.compact u h
      exact ⟨x,.inl hx,k⟩
    · obtain ⟨x,hx,k⟩ := b.compact u h
      exact ⟨x,.inr hx,k⟩

theorem Block.bound (b : F.Block B) (h : A ⊆ B) : F.cl A ⊆ B := by
  intro x hx
  by_contra hn
  exact hx.2 (mem_of_superset (b.outside hx.1 hn) (compl_subset_compl.mpr h))

theorem cl_union_subset (F : Stage α) (A B : Set α) : F.cl (A ∪ B) ⊆ F.cl A ∪ F.cl B := by
  intro x hx
  by_cases ha : Aᶜ ∈ F.N x
  · right
    refine ⟨hx.1,fun hb => hx.2 ?_⟩
    rw [compl_union]
    exact inter_mem ha hb
  · exact .inl ⟨hx.1,ha⟩

theorem Block.trim (a : F.Block A) (b : F.Clopen B) : F.Block (A ∩ B) where
  toClopen := a.toClopen.inter b
  small := a.small.mono inter_subset_left
  compact := by
    intro u hu
    have hu' := Ultrafilter.mem_coe.mpr hu
    obtain ⟨x,hx,k⟩ := a.compact u (Ultrafilter.mem_coe.mp (mem_of_superset hu' inter_subset_left))
    refine ⟨x,⟨hx,?_⟩,k⟩
    by_contra hn
    obtain ⟨y,hy,yn⟩ := Filter.nonempty_of_mem (inter_mem hu' (k (b.outside (a.sub hx) hn)))
    exact yn hy.2

theorem Good.subset_cl (h : F.Good) (ha : A ⊆ F.pts) : A ⊆ F.cl A :=
  fun _ hx => ⟨ha hx,fun h' => (mem_pure.mp (h.point (ha hx) h')) hx⟩

/-- Disjointify countably many compact open neighborhoods by taking first occurrences. -/
theorem Good.countable_hull (h : F.Good) (ha : A ⊆ F.pts) (ac : A.Countable) :
    ∃ W, F.Clopen W ∧ A ⊆ W ∧ W.Countable := by
  classical
  have first : ∀ x : F.cl A, ∃ b, F.Block b ∧ x.val ∈ b := by
    intro x
    obtain ⟨b,hb,xb,_⟩ := h.basis x.property.1 univ_mem
    exact ⟨b,hb,xb⟩
  choose v hv xv using first
  let V := ⋃ i, v i
  have av : F.cl A ⊆ V := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,xv _⟩
  have vs : V ⊆ F.pts := iUnion_subset fun i => (hv i).sub
  have vo : ∀ x ∈ V, V ∈ F.N x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_of_superset ((hv i).inside hi) (subset_iUnion v i)
  have := (h.fair A ac).to_subtype
  have vc : V.Countable := countable_iUnion fun i => (hv i).small
  let D := F.cl V
  have vd : V ⊆ D := h.subset_cl vs
  obtain ⟨e,he⟩ : ∃ e : D → ℕ, Function.Injective e :=
    Set.countable_iff_exists_injective.mp (h.fair V vc)
  have cover : ∀ x : D, ∃ b, F.Block b ∧ x.val ∈ b ∧
      (x.val ∈ V → b ⊆ V) ∧ (x.val ∉ V → b ⊆ Aᶜ) := by
    intro x
    by_cases hx : x.val ∈ V
    · obtain ⟨b,hb,xb,sb⟩ := h.basis x.property.1 (vo _ hx)
      exact ⟨b,hb,xb,fun _ => sb,fun hn => (hn hx).elim⟩
    · have hn : Aᶜ ∈ F.N x.val := by
        by_contra no
        exact hx (av ⟨x.property.1,no⟩)
      obtain ⟨b,hb,xb,sb⟩ := h.basis x.property.1 hn
      exact ⟨b,hb,xb,fun hi => (hx hi).elim,fun _ => sb⟩
  choose U hU xu withinV avoids using cover
  let P (i : D) : Set α := {y | y ∈ U i ∧ ∀ j : D, e j < e i → y ∉ U j}
  have covers : ∀ y ∈ D, ∃ i, y ∈ P i := by
    intro y hy
    obtain ⟨i,hi,mi⟩ := (measure e).wf.has_min {j | y ∈ U j} ⟨⟨y,hy⟩,xu _⟩
    exact ⟨i,hi,fun j hj hu => mi j hu hj⟩
  have unique : ∀ {i j y}, y ∈ P i → y ∈ P j → i = j := by
    intro i j y hi hj
    rcases lt_trichotomy (e i) (e j) with k|k|k
    · exact (hj.2 i k hi.1).elim
    · exact he k
    · exact (hi.2 j k hj.1).elim
  have op : ∀ {i y}, y ∈ P i → P i ∈ F.N y := by
    intro i y hy
    have hf : {j : D | e j < e i}.Finite := (finite_Iio (e i)).preimage he.injOn
    have hm : (⋂ j ∈ {j : D | e j < e i}, (U j)ᶜ) ∈ F.N y :=
      (biInter_mem hf).mpr fun j hj => (hU j).outside ((hU i).sub hy.1) (hy.2 j hj)
    exact mem_of_superset (inter_mem ((hU i).inside hy.1) hm) fun z hz =>
      ⟨hz.1,fun j hj => mem_iInter₂.mp hz.2 j hj⟩
  let W : Set α := {y | ∃ i : D, i.val ∈ V ∧ y ∈ P i}
  have wv : W ⊆ V := by
    rintro y ⟨i,hi,hy⟩
    exact withinV i hi hy.1
  refine ⟨W,⟨wv.trans vs,?_,?_⟩,?_,vc.mono wv⟩
  · rintro y ⟨i,hi,hy⟩
    exact mem_of_superset (op hy) fun _ hz => ⟨i,hi,hz⟩
  · intro y hy hn
    by_cases hd : y ∈ D
    · obtain ⟨i,hi⟩ := covers y hd
      refine mem_of_superset (op hi) ?_
      rintro z hz ⟨j,hj,hz'⟩
      rw [← unique hz hz'] at hj
      exact hn ⟨i,hj,hi⟩
    · have hc : Vᶜ ∈ F.N y := by
        by_contra no
        exact hd ⟨hy,no⟩
      exact mem_of_superset hc (compl_subset_compl.mpr wv)
  · intro y hy
    obtain ⟨i,hi⟩ := covers y (vd (av (h.subset_cl ha hy)))
    exact ⟨i,Classical.byContradiction fun hn => (avoids i hn hi.1) hy,hi⟩

theorem Ext.mk_of_avoids (sub : F.pts ⊆ G.pts) (eq : ∀ x ∈ F.pts, G.N x = F.N x)
    (avoid : ∀ x ∈ G.pts, x ∉ F.pts → ∀ b, F.Block b → bᶜ ∈ G.N x) : F.Ext G where
  sub := sub
  eq := fun x hx => eq x hx
  keep := by
    intro b hb
    refine ⟨⟨hb.sub.trans sub,?_,?_⟩,hb.small,?_⟩
    · intro x hx
      rw [eq x (hb.sub hx)]
      exact hb.inside hx
    · intro x hx hn
      by_cases k : x ∈ F.pts
      · rw [eq x k]
        exact hb.outside k hn
      · exact avoid x hx k b hb
    · intro u hu
      obtain ⟨x,hx,hk⟩ := hb.compact u hu
      exact ⟨x,hx,by rwa [eq x (hb.sub hx)]⟩

theorem Ext.old_cl (e : F.Ext G) (hx : x ∈ F.pts) (hc : x ∈ G.cl A) : x ∈ F.cl A :=
  ⟨hx,by simpa only [e.eq hx] using hc.2⟩

theorem Good.countable_extension (h : F.Good) (e : F.Ext G)
    (cnt : (G.pts \ F.pts).Countable)
    (point : ∀ x ∈ G.pts, x ∉ F.pts → pure x ≤ G.N x)
    (sep : ∀ x ∈ G.pts, x ∉ F.pts → ∀ y, x ≠ y → ({y} : Set α)ᶜ ∈ G.N x)
    (basis : ∀ x ∈ G.pts, x ∉ F.pts → ∀ s ∈ G.N x, ∃ b, G.Block b ∧ x ∈ b ∧ b ⊆ s) :
    G.Good where
  point := by
    intro x hx
    by_cases k : x ∈ F.pts
    · rw [e.eq k]
      exact h.point k
    · exact point x hx k
  sep := by
    intro x hx y hy
    by_cases k : x ∈ F.pts
    · rw [e.eq k]
      exact h.sep k hy
    · exact sep x hx k y hy
  basis := by
    intro x hx s hs
    by_cases k : x ∈ F.pts
    · rw [e.eq k] at hs
      obtain ⟨b,hb,xb,bs⟩ := h.basis k hs
      exact ⟨b,e.keep hb,xb,bs⟩
    · exact basis x hx k s hs
  fair := by
    intro s hs
    refine ((h.fair s hs).union cnt).mono ?_
    intro x hx
    by_cases k : x ∈ F.pts
    · exact .inl (e.old_cl k hx)
    · exact .inr ⟨hx.1,k⟩

theorem Block.sdiff (a : F.Block A) (b : F.Block B) : F.Block (A \ B) := by
  have hb : F.Clopen (A \ B) := by
    refine ⟨fun _ hx => a.sub hx.1,?_,?_⟩
    · intro x hx
      exact inter_mem (a.inside hx.1) (b.outside (a.sub hx.1) hx.2)
    · intro x hx hn
      by_cases k : x ∈ A
      · have l : x ∈ B := Classical.byContradiction fun t => hn ⟨k,t⟩
        exact mem_of_superset (b.inside l) fun _ hy hd => hd.2 hy
      · exact mem_of_superset (a.outside hx k) fun _ hy hd => hy hd.1
  have eq : A ∩ (A \ B) = A \ B := inter_eq_right.mpr sdiff_subset
  simpa only [eq] using a.trim hb

theorem Good.add_isolated {R : Set α} (h : F.Good) (r : R.Countable) (d : Disjoint F.pts R)
    (a : F.Clopen A) :
    ∃ G, F.Ext G ∧ G.Good ∧ G.pts = F.pts ∪ R ∧ G.Clopen (A ∪ R) := by
  classical
  let G : Stage α := ⟨F.pts ∪ R,fun x => if x ∈ F.pts then F.N x else pure x⟩
  have eq : ∀ x ∈ F.pts, G.N x = F.N x := fun x hx => ite_eq_left hx
  have new : ∀ x ∉ F.pts, G.N x = pure x := fun x hx => ite_eq_right hx
  have e : F.Ext G := by
    refine Ext.mk_of_avoids subset_union_left eq ?_
    intro x _ hx b hb
    rw [new x hx]
    exact mem_pure.mpr fun t => hx (hb.sub t)
  refine ⟨G,e,?_,rfl,⟨union_subset_union_left R a.sub,?_,?_⟩⟩
  · apply h.countable_extension e (r.mono fun _ hx => hx.1.resolve_left hx.2)
    · intro x _ hx
      exact (new x hx).ge
    · intro x _ hx y hn
      rw [new x hx]
      exact mem_pure.mpr hn
    · intro x hx hn s hs
      rw [new x hn] at hs
      refine ⟨{x},⟨⟨singleton_subset_iff.mpr hx,?_,?_⟩,countable_singleton _,?_⟩,rfl,
        singleton_subset_iff.mpr (mem_pure.mp hs)⟩
      · intro y hy
        have hxy : y = x := hy
        subst y
        rw [new x hn]
        exact mem_pure.mpr rfl
      · intro y hy ne
        by_cases k : y ∈ F.pts
        · rw [eq _ k]
          exact h.sep k ne
        · rw [new _ k]
          exact mem_pure.mpr ne
      · intro u hu
        refine ⟨x,rfl,?_⟩
        rw [new _ hn]
        exact le_pure_iff.mpr (Ultrafilter.mem_coe.mpr hu)
  · rintro x (hx|hx)
    · rw [eq x (a.sub hx)]
      exact mem_of_superset (a.inside hx) subset_union_left
    · rw [new x (fun k => Set.disjoint_left.mp d k hx)]
      exact mem_pure.mpr (.inr hx)
  · intro x hx hn
    have k : x ∈ F.pts := hx.resolve_right fun hy => hn (.inr hy)
    rw [eq x k]
    exact mem_of_superset (inter_mem (h.active k) (a.outside k fun y => hn (.inl y))) fun _ hy hz =>
      hz.elim hy.2 (fun t => Set.disjoint_left.mp d hy.1 t)

def infinity (F : Stage α) (Y : Set α) : Filter α where
  sets := {s | ∃ b, F.Block b ∧ Y \ b ⊆ s}
  univ_sets := ⟨∅,Block.empty F,subset_univ _⟩
  sets_of_superset := by
    rintro s t ⟨b,hb,bs⟩ st
    exact ⟨b,hb,bs.trans st⟩
  inter_sets := by
    rintro s t ⟨b,hb,bs⟩ ⟨c,hc,ct⟩
    exact ⟨b ∪ c,hb.union hc,fun x hx =>
      ⟨bs ⟨hx.1,fun z => hx.2 (.inl z)⟩,ct ⟨hx.1,fun z => hx.2 (.inr z)⟩⟩⟩

/-- Compactify a countable clopen summand by adjoining a single point. -/
theorem Good.add_one (h : F.Good) (a : F.Clopen A) (ac : A.Countable)
    {p : α} (fresh : p ∉ F.pts) :
    ∃ G, F.Ext G ∧ G.Good ∧ G.pts = insert p F.pts ∧ G.Block (insert p A) := by
  classical
  let Y := insert p A
  let G : Stage α := ⟨insert p F.pts,fun x => if x = p then F.infinity Y else F.N x⟩
  have eq : ∀ x ∈ F.pts, G.N x = F.N x := fun x hx =>
    ite_eq_right (show x ≠ p from fun h' => fresh (h' ▸ hx))
  have ne : ∀ x ∈ G.pts, x ∉ F.pts → x = p := fun _ hx hn => hx.resolve_right hn
  have pn : G.N p = F.infinity Y := ite_eq_left rfl
  have em : Y ∈ G.N p := by
    rw [pn]
    exact ⟨∅,Block.empty F,sdiff_subset⟩
  have e : F.Ext G := by
    refine Ext.mk_of_avoids (subset_insert p _) eq ?_
    intro x hx hn b hb
    rw [ne x hx hn,pn]
    exact ⟨b,hb,fun _ h' => h'.2⟩
  have ky : G.Block Y := by
    refine ⟨⟨insert_subset_insert a.sub,?_,?_⟩,ac.insert p,?_⟩
    · intro x hx
      rcases hx with hx|hx
      · rw [show x = p from hx]
        exact em
      · rw [eq _ (a.sub hx)]
        exact mem_of_superset (a.inside hx) (subset_insert _ _)
    · intro x hx hn
      have k : x ∈ F.pts := hx.resolve_left fun z => hn (.inl z)
      rw [eq _ k]
      refine mem_of_superset (inter_mem (h.active k) (a.outside k fun z => hn (.inr z))) ?_
      intro y hy hs
      rcases hs with hp|ha
      · exact fresh ((show y = p from hp) ▸ hy.1)
      · exact hy.2 ha
    · intro u hu
      by_cases z : ∃ b, F.Block b ∧ b ∈ u
      · obtain ⟨b,hb,bu⟩ := z
        obtain ⟨x,hx,l⟩ := hb.compact u bu
        have k : x ∈ A := by
          by_contra hn
          have mem := inter_mem (h.active (hb.sub hx)) (a.outside (hb.sub hx) hn)
          obtain ⟨y,hy,hs⟩ := Filter.nonempty_of_mem (inter_mem (l mem) (Ultrafilter.mem_coe.mpr hu))
          rcases hs with hp|ha
          · exact fresh ((show y = p from hp) ▸ hy.1)
          · exact hy.2 ha
        exact ⟨x,.inr k,by rwa [eq _ (hb.sub hx)]⟩
      · refine ⟨p,.inl rfl,?_⟩
        rw [pn]
        rintro s ⟨b,hb,bs⟩
        have nc : bᶜ ∈ u := (u.mem_or_compl_mem b).resolve_left fun k => z ⟨b,hb,k⟩
        exact mem_of_superset
          (inter_mem (Ultrafilter.mem_coe.mpr hu) (Ultrafilter.mem_coe.mpr nc)) bs
  refine ⟨G,e,?_,rfl,ky⟩
  apply h.countable_extension e ((countable_singleton p).mono fun x hx => ne x hx.1 hx.2)
  · intro x hx hn
    rw [ne x hx hn,pn]
    apply pure_le_iff.mpr
    rintro s ⟨b,hb,bs⟩
    exact bs ⟨.inl rfl,fun k => fresh (hb.sub k)⟩
  · intro x hx hn y hxy
    have xp := ne x hx hn
    subst x
    by_cases k : y ∈ F.pts
    · obtain ⟨b,hb,yb,_⟩ := h.basis k univ_mem
      rw [pn]
      exact ⟨b,hb,fun z hz hy => hz.2 ((show z = y from hy).symm ▸ yb)⟩
    · exact mem_of_superset em fun z hz hy =>
        (show z = y from hy) ▸ hz |>.elim (fun w => hxy w.symm) (fun w => k (a.sub w))
  · intro x hx hn s hs
    have xp := ne x hx hn
    subst x
    rw [pn] at hs
    obtain ⟨b,hb,bs⟩ := hs
    exact ⟨Y \ b,ky.sdiff (e.keep hb),⟨.inl rfl, fun k => fresh (hb.sub k)⟩,bs⟩

/-- A prescribed clopen part can be completed using precisely a prescribed reserve. -/
def CompleteAt (κ : Cardinal.{0}) (α : Type) : Prop :=
  ∀ (F : Stage α) (A R : Set α), F.Good → F.Clopen A → #A ≤ κ → #R = κ →
    Disjoint F.pts R → ∃ G, F.Ext G ∧ G.Good ∧ G.pts = F.pts ∪ R ∧
      G.Clopen (A ∪ R) ∧ G.Covered (A ∪ R)

theorem complete_zero : CompleteAt ℵ₀ α := by
  intro F A R h a ac rc d
  have ca : A.Countable := mk_le_aleph0_iff.mp ac
  have cr : R.Countable := mk_le_aleph0_iff.mp rc.le
  obtain ⟨p,hp⟩ := mk_ne_zero_iff.mp (show #R ≠ 0 by rw [rc]; exact aleph0_ne_zero)
  obtain ⟨J,e,hj,pts,b⟩ := h.add_isolated (cr.mono (sdiff_subset : R \ {p} ⊆ R))
    (d.mono_right sdiff_subset) a
  have fresh : p ∉ J.pts := by
    rw [pts]
    exact fun k => k.elim (fun t => disjoint_left.mp d t hp) (fun t => t.2 rfl)
  obtain ⟨G,g,hg,pg,w⟩ := hj.add_one b (ca.union (cr.mono sdiff_subset)) fresh
  have eq (B : Set α) : insert p (B ∪ R \ {p}) = B ∪ R := by
    ext x
    simp only [mem_insert_iff,mem_union,Set.mem_sdiff,mem_singleton_iff]
    grind
  rw [pts,eq] at pg
  rw [eq] at w
  exact ⟨G,e.trans g,hg,pg,w.toClopen,fun _ s _ => ⟨_,w,s⟩⟩

/-- Well-ordered recursion with invariants about each stage and each pair of stages. -/
theorem coherent {ι β : Type} [LinearOrder ι] [WellFoundedLT ι] (seed : β)
    (P : ι → β → Prop) (Q : β → β → Prop)
    (step : ∀ (i : ι) (f : Iio i → β), (∀ j, P j.val (f j)) →
      (∀ j k, j < k → Q (f j) (f k)) → ∃ b, P i b ∧ ∀ j, Q (f j) b) :
    ∃ f : ι → β, (∀ i, P i (f i)) ∧ ∀ i j, i < j → Q (f i) (f j) := by
  classical
  let next (i : ι) (r : ∀ j, j < i → β) :=
    if h : ∃ b, P i b ∧ ∀ j : Iio i, Q (r j.val j.property) b then h.choose else seed
  let f := wellFounded_lt.fix (C := fun _ : ι => β) next
  have all (i : ι) : P i (f i) ∧ ∀ j : Iio i, Q (f j.val) (f i) := by
    refine wellFounded_lt.induction (C := fun i : ι => P i (f i) ∧ ∀ j : Iio i, Q (f j.val) (f i)) i ?_
    · intro i ih
      have ex := step i (fun j => f j.val)
        (fun j => (ih j.val j.property).1)
        (fun j k hjk => (ih k.val k.property).2 ⟨j.val,hjk⟩)
      have eq : f i = ex.choose := by
        exact (wellFounded_lt.fix_eq next i).trans (dite_eq_left ex)
      rw [eq]
      exact ex.choose_spec
  exact ⟨f,fun i => (all i).1,fun i j h => (all j).2 ⟨i,h⟩⟩

theorem bound_union {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (a : #A ≤ κ) (b : #B ≤ κ) :
    Cardinal.mk (A ∪ B : Set α) ≤ κ :=
  (mk_union_le _ _).trans ((add_le_add a b).trans (add_eq_self inf).le)

theorem bound_iUnion {ι : Type} {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (i : #ι ≤ κ) (f : ι → Set α) (h : ∀ j, #(f j) ≤ κ) : #(⋃ j, f j) ≤ κ :=
  (mk_iUnion_le f).trans ((mul_le_mul' i (ciSup_le' h)).trans (Cardinal.mul_eq_self inf).le)

theorem index_bound {κ : Cardinal.{0}} (i : (Order.succ κ).ord.ToType) : #(Iio i) ≤ κ := by
  apply Order.lt_succ_iff.mp
  have h := mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])
  rwa [mk_ord_toType] at h

theorem index_bdd {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (s : Set (Order.succ κ).ord.ToType)
    (hc : s.Countable) : BddAbove s := by
  by_contra hn
  have sub : Set.univ ⊆ ⋃ i : s, Iio i.val := by
    intro x _
    by_contra h
    refine hn ⟨x,fun i hi => le_of_not_gt fun xi => h ?_⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,xi⟩
  have h := (mk_le_mk_of_subset sub).trans
    (bound_iUnion inf ((mk_le_aleph0_iff.mpr hc.to_subtype).trans inf)
      (fun i : s => Iio i.val) fun i => index_bound i.val)
  rw [mk_univ,mk_ord_toType] at h
  exact (Order.lt_succ κ).not_ge h

theorem distribute {ι : Type} (A : Set α) (sz : #A ≤ #ι) :
    ∃ t : ι → Set α, A = ⋃ i, t i ∧ ∀ i, (t i).Countable := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp sz
  let t (i : ι) : Set α := {x | ∃ h : x ∈ A, e ⟨x,h⟩ = i}
  refine ⟨t,Subset.antisymm ?_ ?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨e ⟨x,hx⟩,hx,rfl⟩
  · refine iUnion_subset ?_
    rintro i x ⟨hx,_⟩
    exact hx
  · intro i
    apply Set.Subsingleton.countable
    rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
    exact congrArg Subtype.val (e.injective (ex.trans ey.symm))

theorem catch_countable {ι : Type} [Preorder ι]
    (bound : ∀ c : Set ι, c.Countable → BddAbove c)
    (t : ι → Set α) (mono : Monotone t) (s : Set α) (sc : s.Countable)
    (sub : s ⊆ ⋃ i, t i) : ∃ i, s ⊆ t i := by
  choose f hf using fun x : s => mem_iUnion.mp (sub x.property)
  have := sc.to_subtype
  obtain ⟨i,hi⟩ := bound (range f) (countable_range f)
  exact ⟨i,fun x hx => mono (hi (mem_range_self (⟨x,hx⟩ : s))) (hf ⟨x,hx⟩)⟩

def HullAt (κ : Cardinal.{0}) (α : Type) : Prop :=
  ∀ (F : Stage α) (A : Set α), F.Good → A ⊆ F.pts → #A ≤ κ →
    ∃ W, F.Clopen W ∧ A ⊆ W ∧ #W ≤ κ

theorem hull_zero : HullAt ℵ₀ α := by
  intro F A h ha ac
  obtain ⟨W,w,s,c⟩ := h.countable_hull ha (mk_le_aleph0_iff.mp ac)
  exact ⟨W,w,s,mk_le_aleph0_iff.mpr c.to_subtype⟩

/-- The union of an increasing chain of clopen sets is clopen if countable
subfamilies are bounded. This uses only local countability. -/
theorem Good.clopen_union {ι : Type} [Preorder ι] (h : F.Good)
    (bound : ∀ c : Set ι, c.Countable → BddAbove c)
    (t : ι → Set α) (mono : Monotone t) (clop : ∀ i, F.Clopen (t i)) :
    F.Clopen (⋃ i, t i) where
  sub := iUnion_subset fun i => (clop i).sub
  inside := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_of_superset ((clop i).inside hi) (subset_iUnion t i)
  outside := by
    intro x hx hn
    obtain ⟨b,hb,xb,_⟩ := h.basis hx univ_mem
    obtain ⟨i,hi⟩ := catch_countable bound t mono (b ∩ ⋃ i, t i)
      (hb.small.mono inter_subset_left) inter_subset_right
    have ht := (clop i).outside hx (fun k => hn (mem_iUnion.mpr ⟨i,k⟩))
    exact mem_of_superset (inter_mem (hb.inside xb) ht) fun _ hz hm => hz.2 (hi ⟨hz.1,hm⟩)

theorem hull_succ {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (old : HullAt κ α) :
    HullAt (Order.succ κ) α := by
  intro F A h ha ac
  let ι := (Order.succ κ).ord.ToType
  have sz : #ι = Order.succ κ := mk_ord_toType _
  obtain ⟨t,te,tc⟩ := distribute (ι := ι) A (ac.trans sz.ge)
  let P (i : ι) (W : Set α) := F.Clopen W ∧ t i ⊆ W ∧ #W ≤ κ
  have step : ∀ (i : ι) (f : Iio i → Set α), (∀ j, P j.val (f j)) →
      (∀ j k, j < k → f j ⊆ f k) → ∃ W, P i W ∧ ∀ j, f j ⊆ W := by
    intro i f hf _
    have sub : t i ∪ ⋃ j, f j ⊆ F.pts := by
      apply union_subset
      · exact (subset_iUnion t i).trans (te ▸ ha)
      · exact iUnion_subset fun j => (hf j).1.sub
    have sz' := bound_union inf ((mk_le_aleph0_iff.mpr (tc i).to_subtype).trans inf)
      (bound_iUnion inf (index_bound i) f fun j => (hf j).2.2)
    obtain ⟨W,w,s,c⟩ := old F _ h sub sz'
    exact ⟨W,⟨w,subset_union_left.trans s,c⟩,fun j =>
      (subset_iUnion f j).trans (subset_union_right.trans s)⟩
  obtain ⟨f,hf,mf⟩ := coherent ∅ P (· ⊆ ·) step
  have mono : Monotone f := monotone_iff_forall_lt.mpr mf
  have inf' := inf.trans (Order.lt_succ κ).le
  refine ⟨⋃ i, f i,h.clopen_union (index_bdd inf) f mono (fun i => (hf i).1),?_,?_⟩
  · rw [te]
    exact iUnion_mono fun i => (hf i).2.1
  · exact bound_iUnion inf' sz.le f fun i => (hf i).2.2.trans (Order.lt_succ κ).le

theorem Good.of_local
    (loc : ∀ x ∈ F.pts, ∃ G : Stage α, G.Good ∧ G.Ext F ∧ x ∈ G.pts)
    (fair : ∀ s : Set α, s.Countable → (F.cl s).Countable) : F.Good where
  point := by
    intro x hx
    obtain ⟨G,h,e,k⟩ := loc x hx
    rw [e.eq k]
    exact h.point k
  sep := by
    intro x hx y hy
    obtain ⟨G,h,e,k⟩ := loc x hx
    rw [e.eq k]
    exact h.sep k hy
  basis := by
    intro x hx s hs
    obtain ⟨G,h,e,k⟩ := loc x hx
    rw [e.eq k] at hs
    obtain ⟨b,hb,xb,bs⟩ := h.basis k hs
    exact ⟨b,e.keep hb,xb,bs⟩
  fair := fair

theorem chain_union {ι : Type} [LinearOrder ι] (F : Stage α) (t : ι → Stage α)
    (base : ∀ i, F.Ext (t i)) (chain : ∀ i j, i ≤ j → (t i).Ext (t j)) :
    ∃ G, F.Ext G ∧ (∀ i, (t i).Ext G) ∧ G.pts = F.pts ∪ ⋃ i, (t i).pts := by
  classical
  let G : Stage α := ⟨F.pts ∪ ⋃ i, (t i).pts,fun x =>
    if h : ∃ i, x ∈ (t i).pts then (t h.choose).N x else F.N x⟩
  have eq : ∀ i, ∀ x ∈ (t i).pts, G.N x = (t i).N x := by
    intro i x hx
    have ex : ∃ j, x ∈ (t j).pts := ⟨i,hx⟩
    have e : G.N x = (t ex.choose).N x := dite_eq_left ex
    rw [e]
    rcases le_total i ex.choose with h|h
    · exact (chain _ _ h).eq hx
    · exact ((chain _ _ h).eq ex.choose_spec).symm
  have e : F.Ext G := by
    refine Ext.mk_of_avoids subset_union_left ?_ ?_
    · intro x hx
      by_cases k : ∃ i, x ∈ (t i).pts
      · exact (eq k.choose x k.choose_spec).trans ((base _).eq hx)
      · exact dite_eq_right k
    · intro x hx hn b hb
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hx.resolve_left hn)
      rw [eq i x hi]
      exact ((base i).keep hb).outside hi fun w => hn (hb.sub w)
  refine ⟨G,e,?_,rfl⟩
  intro i
  refine Ext.mk_of_avoids ((subset_iUnion (fun i => (t i).pts) i).trans subset_union_right)
    (eq i) ?_
  intro x hx hn b hb
  have k : x ∉ F.pts := fun l => hn ((base i).sub l)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hx.resolve_left k)
  have ij : i ≤ j := le_of_not_ge fun ji => hn ((chain j i ji).sub hj)
  rw [eq j x hj]
  exact ((chain i j ij).keep hb).outside hj fun w => hn (hb.sub w)

/-- At a limit the original points outside the processed part may still be waiting.
If the indices have no countable cofinal subset, every countable subset of the
processed part already lies in a permanent compact open set. -/
theorem good_chain_union {ι : Type} [LinearOrder ι] (F : Stage α) (t : ι → Stage α)
    (z : ι → Set α) (h : F.Good) (ht : ∀ i, (t i).Good)
    (base : ∀ i, F.Ext (t i)) (chain : ∀ i j, i ≤ j → (t i).Ext (t j))
    (mono : Monotone z) (op : ∀ i, (t i).Clopen (z i))
    (cov : ∀ i, (t i).Covered (z i)) (sub : ∀ i, (t i).pts ⊆ F.pts ∪ z i) :
    ∃ G, F.Ext G ∧ (∀ i, (t i).Ext G) ∧ G.pts = F.pts ∪ ⋃ i, (t i).pts ∧ G.Good := by
  obtain ⟨G,e,ee,pts⟩ := chain_union F t base chain
  refine ⟨G,e,ee,pts,Good.of_local ?_ ?_⟩
  · intro x hx
    rw [pts] at hx
    rcases hx with hx|hx
    · exact ⟨F,h,e,hx⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨t i,ht i,ee i,hi⟩
  intro s sc
  by_cases bd : ∀ c : Set ι, c.Countable → BddAbove c
  · obtain ⟨j,hj⟩ := catch_countable bd z mono (s ∩ ⋃ i, z i)
      (sc.mono inter_subset_left) inter_subset_right
    obtain ⟨b,hb,bs⟩ := (ee j).covered (cov j) _ hj (sc.mono inter_subset_left)
    refine ((h.fair s sc).union hb.small).mono ?_
    intro x hx
    by_cases k : x ∈ F.pts
    · exact .inl (e.old_cl k hx)
    right
    by_contra hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((pts ▸ hx.1 : x ∈ F.pts ∪ ⋃ i, (t i).pts).resolve_left k)
    have xi : x ∈ z i := (sub i hi).resolve_left k
    have here : z i ∈ G.N x := by
      rw [(ee i).eq hi]
      exact (op i).inside xi
    exact hx.2 (mem_of_superset (inter_mem here (hb.outside hx.1 hn)) fun _ hz hs =>
      hz.2 (bs ⟨hs,mem_iUnion.mpr ⟨i,hz.1⟩⟩))
  · obtain ⟨c,hc⟩ := not_forall.mp bd
    obtain ⟨cc,unb⟩ := not_imp.mp hc
    have := cc.to_subtype
    have small : (⋃ i : c, (t i.val).cl s).Countable :=
      countable_iUnion fun i => (ht _).fair s sc
    refine ((h.fair s sc).union small).mono ?_
    intro x hx
    by_cases k : x ∈ F.pts
    · exact .inl (e.old_cl k hx)
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((pts ▸ hx.1 : x ∈ F.pts ∪ ⋃ i, (t i).pts).resolve_left k)
    have ex : ∃ j ∈ c, i < j := by
      by_contra hn
      exact unb ⟨i,fun j hj => le_of_not_gt fun l => hn ⟨j,hj,l⟩⟩
    obtain ⟨j,hj,ij⟩ := ex
    exact .inr (mem_iUnion.mpr ⟨⟨j,hj⟩,(ee j).old_cl ((chain i j ij.le).sub hi) hx⟩)

theorem partition_reserve {ι : Type} {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ)
    (size : #ι = Order.succ κ) (R : Set α) (rc : #R = Order.succ κ) :
    ∃ r : ι → Set α, R = ⋃ i, r i ∧ (∀ i, #(r i) = κ) ∧
      ∀ i j, i ≠ j → Disjoint (r i) (r j) := by
  let β := κ.ord.ToType
  have eq : #(ι × β) = #R := by
    rw [mk_prod,lift_id,lift_id,size,show #β = κ from mk_ord_toType _,rc,
      mul_eq_max (inf.trans (Order.lt_succ κ).le) inf,max_eq_left (Order.lt_succ κ).le]
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  let f (i : ι) (b : β) : α := (e (i,b)).val
  have inj {i j : ι} {b c : β} (h : f i b = f j c) : (i,b) = (j,c) :=
    e.injective (Subtype.ext h)
  refine ⟨fun i => range (f i),?_,?_,?_⟩
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨⟨i,b⟩,h⟩ := e.surjective ⟨x,hx⟩
      exact mem_iUnion.mpr ⟨i,b,congrArg Subtype.val h⟩
    · apply iUnion_subset
      rintro i _ ⟨b,rfl⟩
      exact (e (i,b)).property
  · intro i
    exact (mk_range_eq (f i) fun _ _ h => congrArg Prod.snd (inj h)).trans (mk_ord_toType _)
  · intro i j h
    apply disjoint_left.mpr
    rintro x ⟨b,hb⟩ ⟨c,hc⟩
    exact h (congrArg Prod.fst (inj (hb.trans hc.symm)))

/-- A completed region is tracked separately because some of its original
points can have indices later than the current stage. -/
structure Portion {ι : Type} [LinearOrder ι] (κ : Cardinal.{0}) (F : Stage α)
    (A : Set α) (t r : ι → Set α) (i : ι) (p : Stage α × Set α) : Prop where
  base : F.Ext p.1
  good : p.1.Good
  clopen : p.1.Clopen p.2
  cov : p.1.Covered p.2
  small : #p.2 ≤ κ
  take : t i ⊆ p.2
  fresh : r i ⊆ p.2
  bound : p.2 ⊆ A ∪ ⋃ j ≤ i, r j
  domain : p.1.pts ⊆ F.pts ∪ p.2

def Follows (p q : Stage α × Set α) : Prop := p.1.Ext q.1 ∧ p.2 ⊆ q.2

theorem portion_union {ι β : Type} [LinearOrder ι] [LinearOrder β] {κ : Cardinal.{0}}
    {t r : ι → Set α} {R : Set α} (h : F.Good) (a : F.Clopen A)
    (d : Disjoint F.pts R) (rr : ∀ i, r i ⊆ R)
    (index : β → ι) (f : β → Stage α × Set α)
    (p : ∀ j, Portion κ F A t r (index j) (f j))
    (q : ∀ i j, i < j → Follows (f i) (f j)) :
    ∃ G, F.Ext G ∧ G.Good ∧ (∀ i, (f i).1.Ext G) ∧
      G.pts ⊆ F.pts ∪ ⋃ i, (f i).2 ∧ G.Clopen (A ∪ ⋃ i, (f i).2) := by
  have chain : ∀ i j, i ≤ j → (f i).1.Ext (f j).1 := by
    intro i j hij
    rcases hij.eq_or_lt with e|l
    · subst j
      exact Ext.refl _
    · exact (q _ _ l).1
  have mono : Monotone (fun i => (f i).2) :=
    monotone_iff_forall_lt.mpr fun i j l => (q i j l).2
  obtain ⟨G,e,ee,pg,hg⟩ := good_chain_union F (fun i => (f i).1) (fun i => (f i).2)
    h (fun i => (p i).good) (fun i => (p i).base) chain mono
    (fun i => (p i).clopen) (fun i => (p i).cov) (fun i => (p i).domain)
  have dom : G.pts ⊆ F.pts ∪ ⋃ i, (f i).2 := by
    rw [pg]
    refine union_subset subset_union_left (iUnion_subset ?_)
    intro i
    exact (p i).domain.trans (union_subset_union_right _ (subset_iUnion (fun i => (f i).2) i))
  refine ⟨G,e,hg,ee,dom,⟨union_subset (a.sub.trans e.sub)
    (iUnion_subset fun i => (p i).clopen.sub.trans (ee i).sub),?_,?_⟩⟩
  · rintro x (hx|hx)
    · rw [e.eq (a.sub hx)]
      exact mem_of_superset (a.inside hx) subset_union_left
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [(ee i).eq ((p i).clopen.sub hi)]
      exact mem_of_superset ((p i).clopen.inside hi)
        ((subset_iUnion (fun i => (f i).2) i).trans subset_union_right)
  · intro x hx hn
    have k : x ∈ F.pts := (dom hx).resolve_right fun w => hn (.inr w)
    rw [e.eq k]
    refine mem_of_superset (inter_mem (h.active k) (a.outside k fun w => hn (.inl w))) ?_
    intro y hy yz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (yz.resolve_left hy.2)
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp (((p i).bound hi).resolve_left hy.2)
    exact disjoint_left.mp d hy.1 (rr j hj)

theorem complete_succ {κ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (hull : HullAt κ α)
    (old : CompleteAt κ α) : CompleteAt (Order.succ κ) α := by
  intro F A R h a ac rc d
  let ι := (Order.succ κ).ord.ToType
  have sz : #ι = Order.succ κ := mk_ord_toType _
  obtain ⟨t,te,tc⟩ := distribute (ι := ι) A (ac.trans sz.ge)
  obtain ⟨r,re,rs,rd⟩ := partition_reserve inf sz R rc
  have subA (i : ι) : t i ⊆ A := (subset_iUnion t i).trans te.ge
  have subR (i : ι) : r i ⊆ R := (subset_iUnion r i).trans re.ge
  have step : ∀ (i : ι) (f : Iio i → Stage α × Set α),
      (∀ j, Portion κ F A t r j.val (f j)) →
      (∀ j k, j < k → Follows (f j) (f k)) →
      ∃ p, Portion κ F A t r i p ∧ ∀ j, Follows (f j) p := by
    intro i f p q
    obtain ⟨G,e,hg,ee,dom,c⟩ := portion_union h a d subR Subtype.val f p q
    let U := ⋃ j, (f j).2
    have uc : #U ≤ κ := bound_iUnion inf (index_bound i)
      (fun j => (f j).2) fun j => (p j).small
    have tiny : #(t i ∪ U : Set α) ≤ κ :=
      bound_union inf ((mk_le_aleph0_iff.mpr (tc i).to_subtype).trans inf) uc
    have sub : t i ∪ U ⊆ A ∪ U := union_subset_union_left U (subA i)
    obtain ⟨W,cw,sw,wc⟩ := hull G _ hg (sub.trans c.sub) tiny
    let H := W ∩ (A ∪ U)
    have ch : G.Clopen H := cw.inter c
    have th : t i ∪ U ⊆ H := subset_inter sw sub
    have hc : #H ≤ κ := (mk_le_mk_of_subset inter_subset_left).trans wc
    have prev : U ⊆ A ∪ ⋃ j < i, r j := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      rcases (p j).bound hj with ha|hr
      · exact .inl ha
      obtain ⟨k,kj,hk⟩ := mem_iUnion₂.mp hr
      exact .inr (mem_iUnion₂.mpr ⟨k,lt_of_le_of_lt kj j.property,hk⟩)
    have free : Disjoint G.pts (r i) := by
      apply disjoint_left.mpr
      intro x hx hr
      have k : x ∉ F.pts := fun l => disjoint_left.mp d l (subR i hr)
      obtain ⟨j,ji,hj⟩ := mem_iUnion₂.mp
        ((prev ((dom hx).resolve_left k)).resolve_left fun z => k (a.sub z))
      exact disjoint_left.mp (rd j i ji.ne) hj hr
    obtain ⟨J,g,hj,jp,op,cov⟩ := old G H (r i) hg ch hc (rs i) free
    have uh : U ⊆ H := subset_union_right.trans th
    refine ⟨(J,H ∪ r i),⟨e.trans g,hj,op,cov,bound_union inf hc (rs i).le,
      (subset_union_left.trans th).trans subset_union_left,subset_union_right,?_,?_⟩,?_⟩
    · intro x hx
      rcases hx with hx|hx
      · rcases hx.2 with ha|hu
        · exact .inl ha
        rcases prev hu with ha|hr
        · exact .inl ha
        obtain ⟨j,ji,jr⟩ := mem_iUnion₂.mp hr
        exact .inr (mem_iUnion₂.mpr ⟨j,ji.le,jr⟩)
      · exact .inr (mem_iUnion₂.mpr ⟨i,le_rfl,hx⟩)
    · intro x hx
      change x ∈ J.pts at hx
      rw [jp] at hx
      rcases hx with hx|hx
      · exact (dom hx).imp id fun hu => .inl (uh hu)
      · exact .inr (.inr hx)
    · intro j
      exact ⟨(ee j).trans g,
        ((subset_iUnion (fun j => (f j).2) j).trans uh).trans subset_union_left⟩
  obtain ⟨f,p,q⟩ := coherent (F,∅) (Portion κ F A t r) Follows step
  obtain ⟨G,e,hg,ee,dom,c⟩ := portion_union h a d subR id f p q
  let U := ⋃ j, (f j).2
  have ua : A ⊆ U := te.le.trans (iUnion_mono fun i => (p i).take)
  have ur : R ⊆ U := re.le.trans (iUnion_mono fun i => (p i).fresh)
  have eq : A ∪ R = U := by
    refine Subset.antisymm (union_subset ua ur) ?_
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rcases (p i).bound hi with ha|hr
    · exact .inl ha
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hr
    exact .inr (subR j hj)
  have us : U ⊆ G.pts := subset_union_right.trans c.sub
  refine ⟨G,e,hg,?_,?_,?_⟩
  · refine Subset.antisymm (dom.trans ?_) (union_subset e.sub (ur.trans us))
    intro x hx
    rcases hx with k|k
    · exact .inl k
    · exact (eq.ge k).imp (fun t => a.sub t) id
  · rw [eq]
    have w : A ∪ U = U := union_eq_self_of_subset_left ua
    exact w ▸ (show G.Clopen (A ∪ U) from c)
  · intro s ss sc
    have mono : Monotone (fun i => (f i).2) :=
      monotone_iff_forall_lt.mpr fun i j ij => (q _ _ ij).2
    obtain ⟨i,hi⟩ := catch_countable (index_bdd inf) (fun i => (f i).2) mono s sc
      (ss.trans eq.le)
    exact (ee i).covered (p i).cov s hi sc

theorem induction_aleph (n : ℕ) :
    HullAt (aleph (n : Ordinal)) α ∧ CompleteAt (aleph (n : Ordinal)) α := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,aleph_zero]
    exact ⟨hull_zero,complete_zero⟩
  | succ n ih =>
    rw [Nat.cast_succ,← succ_aleph]
    exact ⟨hull_succ (aleph0_le_aleph _) ih.1,complete_succ (aleph0_le_aleph _) ih.1 ih.2⟩

theorem from_empty (n : ℕ) (sz : #α = aleph (n : Ordinal)) :
    ∃ F : Stage α, F.Good ∧ F.pts = Set.univ ∧ F.Covered Set.univ := by
  let E : Stage α := ⟨∅,pure⟩
  have h : E.Good := by
    refine ⟨fun _ hx => hx.elim,fun _ hx => hx.elim,fun _ hx => hx.elim,?_⟩
    exact fun _ _ => countable_empty.mono fun _ hx => hx.1
  have z : #(∅ : Set α) ≤ aleph (n : Ordinal) :=
    (mk_le_aleph0_iff.mpr countable_empty.to_subtype).trans (aleph0_le_aleph _)
  have r : #(Set.univ : Set α) = aleph (n : Ordinal) := mk_univ.trans sz
  obtain ⟨G,_,g,pg,_,u⟩ := (induction_aleph (α := α) n).2 E ∅ Set.univ h
    (Block.empty E).toClopen z r (by simp [E])
  exact ⟨G,g,by simpa only [union_univ] using pg,by simpa only [union_univ] using u⟩

/-- Convert a finished system of filters into an ordinary topological space. -/
theorem realize (h : F.Good) (p : F.pts = Set.univ) (c : F.Covered Set.univ) :
    ∃ _ : TopologicalSpace α,
      (T3Space α ∧ CountablyCompactSpace α ∧
        ∀ x : α, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
      ∀ s : Set α, s.Countable → (closure s).Countable := by
  let _ : TopologicalSpace α := TopologicalSpace.mkOfNhds F.N
  have act (x : α) : x ∈ F.pts := by rw [p]; exact mem_univ x
  have n (x : α) : 𝓝 x = F.N x := by
    apply TopologicalSpace.nhds_mkOfNhds F.N x (fun y => h.point (act y))
    intro y s hs
    obtain ⟨b,hb,yb,bs⟩ := h.basis (act y) hs
    exact mem_of_superset (hb.inside yb) fun _ hz => mem_of_superset (hb.inside hz) bs
  have open_block {b : Set α} (hb : F.Block b) : IsOpen b := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rw [n]
    exact hb.inside hx
  have compact_block {b : Set α} (hb : F.Block b) : IsCompact b := by
    apply isCompact_iff_ultrafilter_le_nhds.mpr
    intro u hu
    obtain ⟨x,hx,l⟩ := hb.compact u (Ultrafilter.mem_coe.mp (le_principal_iff.mp hu))
    exact ⟨x,hx,by rwa [n]⟩
  have t1 : T1Space α := by
    constructor
    intro y
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    rw [n]
    exact h.sep (act x) hx
  have reg : RegularSpace α := by
    constructor
    intro s x hs hn
    have sc : sᶜ ∈ F.N x := by
      rw [← n]
      exact hs.isOpen_compl.mem_nhds hn
    obtain ⟨b,hb,xb,bs⟩ := h.basis (act x) sc
    have m : bᶜ ∈ 𝓝ˢ s := by
      apply mem_nhdsSet_iff_forall.mpr
      intro y hy
      rw [n]
      exact hb.outside (act y) fun k => bs k hy
    exact Filter.disjoint_of_disjoint_of_mem disjoint_compl_left m ((open_block hb).mem_nhds xb)
  have cc : CountablyCompactSpace α := by
    constructor
    apply IsCountablyCompact.of_seq_clusterPt
    intro f _
    obtain ⟨b,hb,sb⟩ := c (range f) (subset_univ _) (countable_range f)
    obtain ⟨x,_,hx⟩ := (compact_block hb).isCountablyCompact.seq_clusterPt f
      (Eventually.of_forall fun m => sb (mem_range_self m))
    exact ⟨x,mem_univ _,hx⟩
  refine ⟨inferInstance,⟨T3Space.mk,cc,?_⟩,?_⟩
  · intro x
    obtain ⟨b,hb,xb,_⟩ := h.basis (act x) univ_mem
    exact ⟨b,open_block hb,xb,hb.small⟩
  · intro s hs
    refine (h.fair s hs).mono ?_
    intro x hx
    refine ⟨act x,?_⟩
    rw [← n]
    exact mem_closure_iff_frequently.mp hx

end Stage

/-- Splendid spaces exist at every finite aleph, in ZFC. -/
theorem splendid_finite (n : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      ((T3Space X ∧ CountablyCompactSpace X ∧
        ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
      ∀ s : Set X, s.Countable → (closure s).Countable) ∧
      Cardinal.mk X = Cardinal.aleph (n : Ordinal) := by
  let X := (aleph (n : Ordinal.{0})).ord.ToType
  have sx : #X = aleph (n : Ordinal) := mk_ord_toType _
  obtain ⟨F,h,p,c⟩ := Stage.from_empty n sx
  obtain ⟨t,r⟩ := Stage.realize h p c
  exact ⟨X,t,r,sx⟩

end SplendidFinite

end

section


/-!
Singular cardinal obstructions for Problem 419

A countably compact, locally countable space of uncountable cardinality has
uncountable cofinality. The same decomposition into small initial segments
also bounds the size of any cofinal family of countable subsets from below.
-/

open Set Cardinal

namespace SplendidSingular

variable {X Y : Type}

/-- Group a family of countable sets into countably many directed unions.
Each union is still smaller than the ambient uncountable cardinal of
countable cofinality. The index type may be smaller than the ambient type. -/
theorem small_directed_unions (hX : ℵ₀ < #X) (hcf : (#X).ord.cof ≤ ℵ₀)
    (hY : #Y ≤ #X) (U : Y → Set X) (hU : ∀ y, (U y).Countable) :
    ∃ (s : Set X) (B : s → Set Y), s.Countable ∧ s.Nonempty ∧ Directed (· ⊆ ·) B ∧
      (∀ y, ∃ i, y ∈ B i) ∧ ∀ i, #(⋃ y ∈ B i, U y) < #X := by
  have : Uncountable X := aleph0_lt_mk_iff.mp hX
  obtain ⟨_, _, ho⟩ := exists_ord_eq_type_lt X
  obtain ⟨s, hs, hs'⟩ := Order.exists_cof_eq X
  rw [ho, Ordinal.cof_type] at hcf
  obtain ⟨e⟩ := (Cardinal.le_def Y X).mp hY
  let B : s → Set Y := fun i => e ⁻¹' Iic i.val
  have hB : Monotone B := fun _ _ hij => preimage_mono (Iic_subset_Iic.mpr hij)
  refine ⟨s, B, le_aleph0_iff_set_countable.mp (hs'.trans_le hcf), hs.nonempty,
    hB.directed_le, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx, hy⟩ := hs (e y)
    exact ⟨⟨x, hx⟩, hy⟩
  · intro i
    have hBi : #(B i) < #X :=
      (mk_preimage_of_injective e (Iic i.val) e.injective).trans_lt (mk_Iic_lt i.val ho hX.le)
    refine (mk_biUnion_le U (B i)).trans_lt (mul_lt_of_lt hX.le hBi (lt_of_le_of_lt ?_ hX))
    exact ciSup_le' fun y => le_aleph0_iff_set_countable.mpr (hU y.val)

/-- Neither separation nor a bound on closures is needed. -/
theorem uncountable_cofinality [TopologicalSpace X] (hX : ℵ₀ < #X)
    (hcc : CountablyCompactSpace X)
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) :
    ℵ₀ < (#X).ord.cof := by
  by_contra! hcf
  choose U hUo hUm hUc using hloc
  obtain ⟨s, B, hs, hsne, hd, hcover, hsmall⟩ :=
    small_directed_unions hX hcf le_rfl U hUc
  have : Countable s := hs
  have : Nonempty s := hsne.to_subtype
  let V : s → Set X := fun i => ⋃ y ∈ B i, U y
  have hVo : ∀ i, IsOpen (V i) := fun _ => isOpen_iUnion fun y => isOpen_iUnion fun _ => hUo y
  have hV : (univ : Set X) ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨i, hi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨x, hi, hUm x⟩⟩
  have hdV : Directed (· ⊆ ·) V := by
    intro i j
    obtain ⟨k, hi, hj⟩ := hd i j
    exact ⟨k, biUnion_subset_biUnion_left hi, biUnion_subset_biUnion_left hj⟩
  obtain ⟨i, hi⟩ := hcc.isCountablyCompact_univ.elim_directed_cover V hVo hV hdV
  exact mk_univ.not_lt ((mk_le_mk_of_subset hi).trans_lt (hsmall i))

/-- The cofinality of the initial ordinal of aleph-omega is omega. -/
theorem aleph_omega_cofinality (hX : #X = aleph Ordinal.omega0) :
    (#X).ord.cof = ℵ₀ := by
  rw [hX, ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

/-- There is no good space of cardinality aleph-omega. -/
theorem no_good_aleph_omega [TopologicalSpace X] (hX : #X = aleph Ordinal.omega0) :
    ¬ (T3Space X ∧ CountablyCompactSpace X ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) := by
  rintro ⟨_, hcc, hloc⟩
  have hu : ℵ₀ < #X := hX.symm ▸ aleph0_lt_aleph.mpr Ordinal.omega0_pos
  exact (uncountable_cofinality hu hcc hloc).ne' (aleph_omega_cofinality hX)

/-- In particular, there is no splendid space of this cardinality. -/
theorem no_splendid_aleph_omega [TopologicalSpace X] (hX : #X = aleph Ordinal.omega0) :
    ¬ ((T3Space X ∧ CountablyCompactSpace X ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
      ∀ s : Set X, s.Countable → (closure s).Countable) :=
  fun h => no_good_aleph_omega hX h.1


/-- A family cofinal under inclusion among countable subsets of an uncountable
type of countable cofinality has strictly larger cardinality than that type. -/
theorem cofinal_family_larger (hX : ℵ₀ < #X) (hcf : (#X).ord.cof ≤ ℵ₀)
    {F : Set (Set X)} (hsmall : ∀ u ∈ F, u.Countable)
    (hcof : ∀ s : Set X, s.Countable → ∃ u ∈ F, s ⊆ u) : #X < #F := by
  by_contra! hF
  obtain ⟨s, B, hs, _, _, hcover, hlt⟩ :=
    small_directed_unions hX hcf hF (fun y : F => y.val) (fun y => hsmall y.val y.property)
  have : Countable s := hs
  have hmiss : ∀ i, ∃ x : X, x ∉ ⋃ y ∈ B i, y.val := by
    intro i
    exact not_univ_subset.mp fun h => mk_univ.not_lt ((mk_le_mk_of_subset h).trans_lt (hlt i))
  choose x hx using hmiss
  obtain ⟨u, hu, hxu⟩ := hcof (range x) (countable_range x)
  obtain ⟨i, hi⟩ := hcover ⟨u, hu⟩
  exact hx i (mem_iUnion₂.mpr ⟨⟨u, hu⟩, hi, hxu (mem_range_self i)⟩)

/-- A cofinal family of countable sets with only countably many traces on
every countable subset. -/
def IsCofinalKurepa (F : Set (Set X)) : Prop :=
  (∀ u ∈ F, u.Countable) ∧
  (∀ s : Set X, s.Countable → ∃ u ∈ F, s ⊆ u) ∧
  (∀ s : Set X, s.Countable → ((fun u => u ∩ s) '' F).Countable)

/-- Pulling back a cofinal Kurepa family along an embedding preserves all
three requirements, including the bound on traces. -/
theorem IsCofinalKurepa.preimage {F : Set (Set Y)} (hF : IsCofinalKurepa F) (e : X ↪ Y) :
    IsCofinalKurepa ((fun u => e ⁻¹' u) '' F) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hF.1 u hu).preimage e.injective
  · intro s hs
    obtain ⟨u, hu, hsu⟩ := hF.2.1 _ (hs.image e)
    exact ⟨e ⁻¹' u, mem_image_of_mem _ hu, fun x hx => hsu (mem_image_of_mem e hx)⟩
  · intro s hs
    refine ((hF.2.2 _ (hs.image e)).image (fun u => e ⁻¹' u)).mono ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u ∩ e '' s, mem_image_of_mem _ hu, by simp only [preimage_inter, e.injective.preimage_image]⟩

/-- A pair-coloring consequence of a Chang-type reflection statement.
This is an explicit hypothesis, with no assumption that it holds in ZFC. -/
def PairReflection (I X : Type) : Prop :=
  ∀ d : I → I → X, ∃ a : Set I, ¬ a.Countable ∧ (image2 d a a).Countable

/-- A substructure closed under one binary operation suffices, provided
the named copy of the smaller type has countable intersection with it. -/
theorem pairReflection_of_closed_substructures {I : Type} (e : X ↪ I)
    (h : ∀ f : I → I → I, ∃ a : Set I, ¬ a.Countable ∧ (e ⁻¹' a).Countable ∧
      ∀ i ∈ a, ∀ j ∈ a, f i j ∈ a) : PairReflection I X := by
  intro d
  obtain ⟨a, ha, hsmall, hclosed⟩ := h (fun i j => e (d i j))
  refine ⟨a, ha, hsmall.mono ?_⟩
  rintro _ ⟨i, hi, j, hj, rfl⟩
  exact hclosed i hi j hj

/-- A distinguishing point for each pair of different members gives a
coloring. On any uncountable set of indices its image must be uncountable,
since the traces on that image distinguish all those members. -/
theorem no_pairReflection_of_countable_traces {I : Type} [Nonempty X]
    {F : Set (Set X)} (htr : ∀ s : Set X, s.Countable → ((fun u => u ∩ s) '' F).Countable)
    (e : I ↪ F) : ¬ PairReflection I X := by
  have hsep : ∀ i j : I, ∃ x : X, (x ∈ (e i).val ↔ x ∈ (e j).val) → i = j := by
    intro i j
    by_cases h : i = j
    · exact ⟨Classical.arbitrary X, fun _ => h⟩
    by_contra! h'
    exact h (e.injective (Subtype.ext (Set.ext fun x => (h' x).1)))
  choose d hd using hsep
  intro hreflect
  obtain ⟨a, ha, hcount⟩ := hreflect d
  let s := image2 d a a
  have hmap : MapsTo (fun i => (e i).val ∩ s) a ((fun u => u ∩ s) '' F) :=
    fun i _ => mem_image_of_mem _ (e i).property
  apply ha
  refine hmap.countable_of_injOn ?_ (htr s hcount)
  intro i hi j hj heq
  have hx : d i j ∈ s := mem_image2_of_mem hi hj
  apply hd i j
  simpa only [mem_inter_iff, hx, and_true] using Set.ext_iff.mp heq (d i j)

/-- Conditional obstruction at aleph-omega and every larger cardinal.
Only this implication uses reflection. The two nonexistence theorems
for spaces above are unconditional. -/
theorem no_cofinal_kurepa_above_aleph_omega {I : Type}
    (hX : #X = aleph Ordinal.omega0) (hY : #X ≤ #Y) (hI : #I = Order.succ #X)
    (hreflect : PairReflection I X) : ¬ ∃ F : Set (Set Y), IsCofinalKurepa F := by
  rintro ⟨F, hF⟩
  obtain ⟨e⟩ := (Cardinal.le_def X Y).mp hY
  have hG := hF.preimage e
  have hu : ℵ₀ < #X := hX.symm ▸ aleph0_lt_aleph.mpr Ordinal.omega0_pos
  have : Uncountable X := aleph0_lt_mk_iff.mp hu
  have hlt := cofinal_family_larger hu (aleph_omega_cofinality hX).le hG.1 hG.2.1
  obtain ⟨f⟩ := (Cardinal.le_def I _).mp (hI.trans_le (Order.succ_le_of_lt hlt))
  exact no_pairReflection_of_countable_traces hG.2.2 f hreflect

end SplendidSingular

end

section


/-!
From splendid spaces to cofinal Kurepa families

The compact open subsets suffice. For cofinality, work inside the compact
closure of a countable open neighborhood of the prescribed closed set.
For the trace bound, restrict to the countable compact open set so obtained.
These arguments only require Hausdorff separation.
-/

open Set TopologicalSpace

namespace SplendidCofinal

variable {X : Type} [TopologicalSpace X]

/-- A countable compact Hausdorff space embeds in a countable product of
real lines by choosing one continuous function per pair of distinct points. -/
theorem secondCountable_of_countable_compact (X : Type) [TopologicalSpace X]
    [Countable X] [CompactSpace X] [T2Space X] : SecondCountableTopology X := by
  let D := {p : X × X // p.1 ≠ p.2}
  have h : ∀ p : D, ∃ f : X → ℝ, Continuous f ∧ f p.val.1 ≠ f p.val.2 :=
    fun p => separatesPoints_continuous_of_t35Space p.property
  choose f hf hsep using h
  let e : X → D → ℝ := fun x p => f p x
  have he : Continuous e := continuous_pi hf
  have hi : Function.Injective e := by
    intro x y hxy
    by_contra hne
    exact hsep ⟨(x, y), hne⟩ (congrFun hxy ⟨(x, y), hne⟩)
  exact (he.isClosedEmbedding hi).isEmbedding.secondCountableTopology

/-- Local countability bounds every compact subset by a finite union of
countable open neighborhoods. -/
theorem countable_of_compact
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable)
    {K : Set X} (hK : IsCompact K) : K.Countable := by
  choose U hUo hUm hUc using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hUm x⟩)
  exact (t.finite_toSet.countable.biUnion fun x _ => hUc x).mono ht

/-- Countable closures are compact in a countably compact space. -/
theorem compact_closure [CountablyCompactSpace X] {s : Set X}
    (hs : (closure s).Countable) : IsCompact (closure s) :=
  IsLindelof.isCompact isClosed_closure.isCountablyCompact hs.isLindelof

/-- Choose a relative clopen set inside an open set of the ambient space.
It is then open in the ambient space as well. -/
theorem compact_open_hull [T2Space X] [CountablyCompactSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable)
    (hfair : ∀ s : Set X, s.Countable → (closure s).Countable)
    {a : Set X} (ha : a.Countable) : ∃ C : Set X, IsCompact C ∧ IsOpen C ∧ a ⊆ C := by
  choose U hUo hUm hUc using hloc
  let B := ⋃ x ∈ closure a, U x
  have hB : IsOpen B := isOpen_biUnion fun x _ => hUo x
  have hsmall : B.Countable := (hfair a ha).biUnion fun x _ => hUc x
  have haB : closure a ⊆ B := fun x hx => mem_iUnion₂.mpr ⟨x, hx, hUm x⟩
  let K := closure B
  have hK : K.Countable := hfair B hsmall
  have : Countable K := hK
  have : CompactSpace K := isCompact_iff_compactSpace.mp (compact_closure hK)
  let j : K → X := Subtype.val
  have hj : Continuous j := continuous_subtype_val
  obtain ⟨V, hV, haV, hVB⟩ := exists_clopen_of_closed_subset_open
    (isClosed_closure.preimage hj) (hB.preimage hj) (preimage_mono haB)
  refine ⟨j '' V, hV.isClosed.isCompact.image hj, ?_, ?_⟩
  · obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV.isOpen
    have heq : j '' V = B ∩ W := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hVB hy, show y ∈ j ⁻¹' W from hWV.symm ▸ hy⟩
      · rintro ⟨hxB, hxW⟩
        refine ⟨⟨x, subset_closure hxB⟩, ?_, rfl⟩
        rw [← hWV]
        exact hxW
    rw [heq]
    exact hB.inter hW
  · intro x hx
    exact ⟨⟨x, subset_closure (haB (subset_closure hx))⟩, haV (subset_closure hx), rfl⟩

/-- Traces on a subset of a countable compact Hausdorff subspace are
images of relative clopen sets in that subspace. -/
theorem countable_traces [T2Space X] {a K : Set X} (haK : a ⊆ K)
    (hsmall : K.Countable) (hK : IsCompact K) :
    ((fun s => a ∩ s) '' {s : Set X | IsCompact s ∧ IsOpen s}).Countable := by
  have : Countable K := hsmall
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Countable (Clopens K) :=
    Clopens.countable_iff_secondCountable.mpr (secondCountable_of_countable_compact K)
  let f : Clopens K → Set X := fun V => a ∩ (Subtype.val '' (V : Set K))
  refine (countable_range f).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  have hcl : IsClopen s := ⟨hs.1.isClosed, hs.2⟩
  have hpre : IsClopen ((Subtype.val : K → X) ⁻¹' s) := hcl.preimage continuous_subtype_val
  refine ⟨⟨_, hpre⟩, ?_⟩
  change a ∩ (Subtype.val '' ((Subtype.val : K → X) ⁻¹' s)) = a ∩ s
  rw [Subtype.image_preimage_val, ← inter_assoc, inter_eq_self_of_subset_left haK]

/-- The forward implication of Problem 419, with only Hausdorff separation. -/
theorem exists_cofinal_kurepa [T2Space X] [CountablyCompactSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable)
    (hfair : ∀ s : Set X, s.Countable → (closure s).Countable) :
    ∃ F : Set (Set X), (∀ s ∈ F, s.Countable) ∧
      ∀ a : Set X, a.Countable → (∃ s ∈ F, a ⊆ s) ∧ ((fun s => a ∩ s) '' F).Countable := by
  refine ⟨{s : Set X | IsCompact s ∧ IsOpen s}, fun _ hs => countable_of_compact hloc hs.1, ?_⟩
  intro a ha
  obtain ⟨C, hCc, hCo, haC⟩ := compact_open_hull hloc hfair ha
  exact ⟨⟨C, ⟨hCc, hCo⟩, haC⟩, countable_traces haC (countable_of_compact hloc hCc) hCc⟩

end SplendidCofinal

end

/- The following precise platform formulation of Chapter 20, question 419
comes from the Formal Conjectures Authors, Apache 2.0,
https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Books/OpenProblemsInTopologyII/Chapter20.lean . -/
namespace CountableCoverTest

open Cardinal hiding univ
open Set SplendidSingular
open scoped Cardinal

def Spaces (κ : Cardinal.{0}) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X),
    ((T3Space X ∧ CountablyCompactSpace X ∧
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
      ∀ s : Set X, s.Countable → (closure s).Countable) ∧ mk X = κ

def Families (κ : Cardinal.{0}) : Prop :=
  ∃ (Y : Type) (F : Set (Set Y)), mk Y = κ ∧ (∀ s ∈ F, s.Countable) ∧
    ∀ a : Set Y, a.Countable →
      (∃ s ∈ F, a ⊆ s) ∧ ((fun s => a ∩ s) '' F).Countable

noncomputable abbrev limitCard : Cardinal.{0} := aleph Ordinal.omega0

theorem from_spaces {κ : Cardinal.{0}} (h : Spaces κ) : Families κ := by
  obtain ⟨X,_,⟨⟨_,_,loc⟩,fair⟩,hX⟩ := h
  obtain ⟨F,hF,hrest⟩ := SplendidCofinal.exists_cofinal_kurepa loc fair
  exact ⟨X,F,hX,hF,hrest⟩

theorem shrink_family {κ ν : Cardinal.{0}} (le : ν ≤ κ) (h : Families κ) :
    Families ν := by
  obtain ⟨Y,F,hY,hs,ha⟩ := h
  have hF : IsCofinalKurepa F := by
    refine ⟨hs,fun s hc => (ha s hc).1,fun s hc => ?_⟩
    simpa only [inter_comm _ s] using (ha s hc).2
  let Z := ν.ord.ToType
  have hZ : mk Z = ν := mk_ord_toType _
  obtain ⟨e⟩ := (le_def Z Y).mp (hZ.trans_le (le.trans_eq hY.symm))
  obtain ⟨hg,hc,ht⟩ := hF.preimage e
  refine ⟨Z,_,hZ,hg,fun s h => ⟨hc s h,?_⟩⟩
  simpa only [inter_comm s] using ht s h

theorem below_limit {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ) (k : κ < limitCard) : Spaces κ := by
  obtain ⟨α,rfl⟩ := mem_range_aleph_iff.mpr h
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (aleph_lt_aleph.mp k)
  exact SplendidFinite.splendid_finite n

theorem no_limit_space : ¬ Spaces limitCard := by
  rintro ⟨X,_,hX,e⟩
  exact no_splendid_aleph_omega e hX

/-- Every possible failure of the published equivalence forces failure already
at the first limit aleph. No hypothesis on the size of the family is added. -/
theorem first_failure {κ : Cardinal.{0}} (h : ℵ₀ ≤ κ)
    (bad : ¬ (Spaces κ ↔ Families κ)) :
    limitCard ≤ κ ∧ Families limitCard ∧ ¬ Spaces limitCard := by
  have f : Families κ := by
    by_contra hf
    exact bad ⟨from_spaces, fun g => (hf g).elim⟩
  have le : limitCard ≤ κ := le_of_not_gt fun k =>
    bad ⟨from_spaces, fun _ => below_limit h k⟩
  exact ⟨le,shrink_family le f,no_limit_space⟩

theorem interval (θ : Cardinal.{0}) :
    (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → κ ≤ θ → (Spaces κ ↔ Families κ)) ↔
    θ < limitCard ∨ ¬ Families limitCard := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun k f =>
      no_limit_space ((h _ (aleph0_le_aleph _) (le_of_not_gt k)).mpr f)
  · intro b κ h k
    by_contra hb
    obtain ⟨le,f,_⟩ := first_failure h hb
    exact b.elim (fun t => t.not_ge (le.trans k)) (fun hf => hf f)

theorem global_criterion :
    (by
  classical
  exact
    ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
          ((∃ (X : Type) (_ : TopologicalSpace X), ((T3Space X ∧ CountablyCompactSpace X ∧
        ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧ ∀ s : Set X, s.Countable → (closure s).Countable) ∧ (Cardinal.mk X) = κ) ↔
            (∃ (Y : Type) (F : Set (Set Y)), (Cardinal.mk Y) = κ ∧ (∀ s ∈ F, s.Countable) ∧
              ∀ a : Set Y, a.Countable →
                (∃ s ∈ F, a ⊆ s) ∧ (Set.image (fun s ↦ a ∩ s) F).Countable))) ↔ ¬ Families limitCard := by
  change (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (Spaces κ ↔ Families κ)) ↔ _
  constructor
  · intro h f
    exact no_limit_space ((h _ (aleph0_le_aleph _)).mpr f)
  · intro h κ hk
    exact (interval κ).mpr (.inr h) κ hk le_rfl

/-- If the equivalence holds globally, it describes precisely an initial
segment. If it fails, the two predicates already differ at its upper endpoint. -/
theorem cutoff (h : ¬ Families limitCard) (κ : Cardinal.{0}) (hk : ℵ₀ ≤ κ) :
    (Spaces κ ↔ κ < limitCard) ∧ (Families κ ↔ κ < limitCard) := by
  have upper (f : Families κ) : κ < limitCard :=
    lt_of_not_ge fun k => h (shrink_family k f)
  exact ⟨⟨fun s => upper (from_spaces s),below_limit hk⟩,
    ⟨upper,fun hlt => from_spaces (below_limit hk hlt)⟩⟩

theorem of_reflection {X I : Type} (hx : mk X = limitCard)
    (hi : mk I = Order.succ (mk X)) (hr : PairReflection I X) : ¬ Families limitCard := by
  rintro ⟨Y,F,hy,hf,h⟩
  apply no_cofinal_kurepa_above_aleph_omega hx (hx.trans hy.symm).le hi hr
  refine ⟨F,hf,fun s hc => (h s hc).1,fun s hc => ?_⟩
  simpa only [inter_comm _ s] using (h s hc).2

end CountableCoverTest

/-!
Weight reflection from the published solution to Problem 461.
References and exact limits in WeightSources.md. The family-size formula and
the principal lower set construction are due to P. Nyikos, Lemma 1.1 and
Theorem 1.2 of https://people.math.sc.edu/nyikos/Ku.pdf .
The synthesis uses the exact posted 419, which fixes only the ground cardinal.
-/

namespace WeightReflection

open CountableCoverTest
open Cardinal hiding univ
open scoped Cardinal
open Set

variable {X Y : Type} {κ ν : Cardinal.{0}} {F : Set (Set X)}

def Covers (F : Set (Set X)) : Prop :=
  (∀ s ∈ F, s.Countable) ∧ ∀ a : Set X, a.Countable → ∃ s ∈ F, a ⊆ s

def Thin (F : Set (Set X)) : Prop :=
  ∀ a : Set X, a.Countable → ((fun s => a ∩ s) '' F).Countable

def Sizes (κ : Cardinal.{0}) : Set Cardinal.{0} :=
  {δ | ∃ (X : Type) (G : Set (Set X)), mk X = κ ∧ Covers G ∧ mk G = δ}

noncomputable def cost (κ : Cardinal.{0}) := sInf (Sizes κ)

def Occurs (κ : Cardinal.{0}) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
    (∀ s : Set X, s.Countable → IsCompact (closure s)) ∧
    (∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ TopologicalSpace.MetrizableSpace U) ∧
    IsLeast {c | ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ mk B = c} κ

theorem correspondence (hκ : ℵ₀ ≤ κ) : Atlas461.HasFamily κ ↔ Occurs κ :=
  Conjectures.BookProblems.BookProblem461 κ hκ

theorem covers_lower (hX : ℵ₀ < mk X) (hF : Covers F) :
    mk X ≤ mk F :=
  Atlas461.family_lower hX hF.1 hF.2

/-- Every traced family of countable sets injects up to countable fibers
into any family cofinal for countable sets on a larger ground set. -/
theorem thin_bound (f : ∀ a ∈ F, a.Countable) (t : Thin F)
    {G : Set (Set Y)} (g : Covers G) (e : X ↪ Y) (b : ℵ₀ ≤ mk G) :
    mk F ≤ mk G := by
  let L (u : G) := (fun s : Set X => (e ⁻¹' u.val) ∩ s) '' F
  have sub : F ⊆ ⋃ u : G, L u := by
    intro s hs
    obtain ⟨u,hu,he⟩ := g.2 _ ((f s hs).image e)
    have h : s ⊆ e ⁻¹' u := fun x hx => he (mem_image_of_mem e hx)
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,s,hs,inter_eq_self_of_subset_right h⟩
  refine (mk_le_mk_of_subset sub).trans
    (SplendidFinite.Stage.bound_iUnion b le_rfl L (fun u => ?_))
  exact (le_aleph0_iff_set_countable.mpr
    (t _ ((g.1 _ u.property).preimage e.injective))).trans b

theorem lower {δ : Cardinal.{0}} (h : ℵ₀ < κ) (p : δ ∈ Sizes κ) : κ ≤ δ := by
  obtain ⟨Y,G,rfl,g,rfl⟩ := p
  exact covers_lower h g

theorem optimal (h : ℵ₀ < mk X) (f : Covers F) (t : Thin F) :
    IsLeast (Sizes (mk X)) (mk F) := by
  refine ⟨⟨X,F,rfl,f,rfl⟩, ?_⟩
  rintro δ ⟨Y,G,hY,g,rfl⟩
  obtain ⟨e⟩ := (le_def X Y).mp hY.ge
  exact thin_bound f.1 t g e (h.le.trans (hY.ge.trans (covers_lower (h.trans_eq hY.symm) g)))

theorem at_cost (h : ℵ₀ < mk X) (f : Covers F) (t : Thin F) :
    mk F = cost (mk X) :=
  (optimal h f t).csInf_eq.symm

def lowerSet (F : Set (Set X)) (s : Set X) := {v : F | v.val ⊆ s}

/-- Restricting to the ground set A identifies the entire trace of
the principal lower set on every subfamily supported by A. -/
theorem principal (f : Covers F) (t : Thin F) :
    ∃ H : Set (Set F), Covers H ∧ Thin H ∧ mk H ≤ mk F := by
  let H := lowerSet F '' F
  have small : ∀ a ∈ H, a.Countable := by
    rintro _ ⟨s,hs,rfl⟩
    apply ((t s (f.1 _ hs)).preimage
      (f := (Subtype.val : F → Set X)) Subtype.val_injective).mono
    intro v hv
    exact ⟨v.val,v.property,inter_eq_self_of_subset_right hv⟩
  have support (a : Set F) (ha : a.Countable) : (⋃ v ∈ a, v.val).Countable :=
    ha.biUnion fun v _ => f.1 _ v.property
  refine ⟨H,⟨small,?_⟩,?_,mk_image_le⟩
  · intro a ha
    obtain ⟨s,hs,hsub⟩ := f.2 _ (support a ha)
    refine ⟨_,mem_image_of_mem (lowerSet F) hs,?_⟩
    intro v hv x hx
    exact hsub (mem_iUnion₂.mpr ⟨v,hv,hx⟩)
  · intro a ha
    let A := ⋃ v ∈ a, v.val
    apply ((t A (support a ha)).image (fun s => a ∩ lowerSet F s)).mono
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    refine ⟨A ∩ s,mem_image_of_mem _ hs,?_⟩
    ext v
    constructor
    · exact fun ⟨hv,h⟩ => ⟨hv,fun _ h' => (h h').2⟩
    · rintro ⟨hv,h⟩
      exact ⟨hv,fun _ h' => ⟨mem_iUnion₂.mpr ⟨v,hv,h'⟩,h h'⟩⟩

theorem as_family (f : Covers F) (t : Thin F) : Families (mk X) :=
  ⟨X,F,rfl,f.1,fun a ha => ⟨f.2 a ha,t a ha⟩⟩

theorem recover (h : Families κ) :
    ∃ (X : Type) (F : Set (Set X)), mk X = κ ∧ Covers F ∧ Thin F := by
  obtain ⟨X,F,hX,hF,h⟩ := h
  exact ⟨X,F,hX,⟨hF,fun a ha => (h a ha).1⟩,fun a ha => (h a ha).2⟩

/-- Restrict to infinite members, without imposing an extra size condition. -/
theorem realize (hκ : ℵ₀ < κ) (h : Families κ) :
    κ ≤ cost κ ∧ Occurs (cost κ) := by
  obtain ⟨X,F,rfl,f,t⟩ := recover h
  obtain ⟨e⟩ := (le_def ℕ X).mp (mk_nat.trans_le hκ.le)
  let G := {s ∈ F | s.Infinite}
  have g : Covers G := by
    refine ⟨fun s hs => f.1 _ hs.1,?_⟩
    intro a ha
    obtain ⟨s,hs,hsub⟩ := f.2 _ (ha.union (countable_range e))
    exact ⟨s,⟨hs,(infinite_range_of_injective e.injective).mono
      (subset_union_right.trans hsub)⟩,subset_union_left.trans hsub⟩
  have tg : Thin G := fun a ha =>
    (t a ha).mono (image_mono (show G ⊆ F from fun _ hs => hs.1))
  rw [← at_cost hκ g tg]
  have ge := covers_lower hκ g
  exact ⟨ge,(correspondence (hκ.le.trans ge)).mp
    ⟨X,G,⟨fun s hs => ⟨g.1 _ hs,hs.2⟩,fun a ha => ⟨g.2 a ha,tg a ha⟩⟩,rfl⟩⟩

theorem reflect (hκ : ℵ₀ < κ) (w : Occurs κ) :
    Families κ ∧ cost κ = κ := by
  obtain ⟨X,F,⟨hf,ht⟩,rfl⟩ := (correspondence hκ.le).mpr w
  obtain ⟨H,g,u,b⟩ := principal
    (F := F) ⟨fun s hs => (hf s hs).1,fun a ha => (ht a ha).1⟩
    (fun a ha => (ht a ha).2)
  exact ⟨as_family g u,(at_cost hκ g u).symm.trans (le_antisymm b (covers_lower hκ g))⟩

theorem weight_iff (hκ : ℵ₀ < κ) :
    Occurs κ ↔ Families κ ∧ cost κ = κ := by
  refine ⟨reflect hκ,?_⟩
  rintro ⟨h,e⟩
  exact e ▸ (realize hκ h).2

theorem least (hκ : ℵ₀ < κ) (h : Families κ) :
    IsLeast {δ | κ ≤ δ ∧ Occurs δ} (cost κ) := by
  refine ⟨realize hκ h,?_⟩
  rintro δ ⟨k,w⟩
  obtain ⟨X,F,rfl,f,t⟩ := recover h
  obtain ⟨fδ,eδ⟩ := reflect (hκ.trans_le k) w
  obtain ⟨Y,G,rfl,g,u⟩ := recover fδ
  rw [← at_cost hκ f t]
  have eq := (at_cost (hκ.trans_le k) g u).trans eδ
  obtain ⟨j⟩ := (le_def X Y).mp k
  exact (thin_bound f.1 t g j ((hκ.le.trans k).trans_eq eq.symm)).trans_eq eq

theorem least_iff (hκ : ℵ₀ < κ) :
    Families κ ↔ IsLeast {δ | κ ≤ δ ∧ Occurs δ} (cost κ) :=
  ⟨least hκ,fun h => shrink_family h.1.1 (reflect (hκ.trans_le h.1.1) h.1.2).1⟩

theorem sizes_nonempty (κ : Cardinal.{0}) : (Sizes κ).Nonempty := by
  let X := κ.ord.ToType
  let G := {s : Set X | s.Countable}
  exact ⟨_,X,G,mk_ord_toType _,⟨fun _ h => h,fun a ha => ⟨a,ha,Subset.rfl⟩⟩,rfl⟩

theorem cost_mem (κ : Cardinal.{0}) : cost κ ∈ Sizes κ :=
  csInf_mem (sizes_nonempty κ)

theorem inflation (hκ : ℵ₀ < κ) : κ ≤ cost κ :=
  lower hκ (cost_mem κ)

/-- Pulling a cofinal family back along an embedding needs no trace bound. -/
theorem cost_mono (h : κ ≤ ν) : cost κ ≤ cost ν := by
  obtain ⟨Y,G,hY,g,b⟩ := cost_mem ν
  let X := κ.ord.ToType
  have hX : mk X = κ := mk_ord_toType _
  obtain ⟨e⟩ := (le_def X Y).mp (hX.trans_le (h.trans_eq hY.symm))
  let F := (fun u => e ⁻¹' u) '' G
  have f : Covers F := by
    constructor
    · rintro _ ⟨s,hs,rfl⟩
      exact (g.1 s hs).preimage e.injective
    intro a ha
    obtain ⟨s,hs,hle⟩ := g.2 _ (ha.image e)
    exact ⟨_,mem_image_of_mem _ hs,fun _ hx => hle (mem_image_of_mem _ hx)⟩
  have hm : mk F ∈ Sizes κ := ⟨X,F,hX,f,rfl⟩
  exact (csInf_le (OrderBot.bddBelow _) hm).trans (mk_image_le.trans_eq b)

theorem singular_jump (hκ : ℵ₀ < κ) (hc : κ.ord.cof ≤ ℵ₀) : κ < cost κ := by
  obtain ⟨X,F,hX,f,hF⟩ := cost_mem κ
  rw [← hX] at hc
  exact hX.symm.trans_lt
    ((SplendidSingular.cofinal_family_larger (hκ.trans_eq hX.symm) hc f.1 f.2).trans_eq hF)

theorem no_singular (hκ : ℵ₀ < κ) (hc : κ.ord.cof ≤ ℵ₀) : ¬ Occurs κ :=
  fun w => (singular_jump hκ hc).ne' (reflect hκ w).2

theorem plateau (hκ : ℵ₀ < κ) (h : Families κ) (lo : κ ≤ ν) (hi : ν ≤ cost κ) :
    Families ν ∧ cost ν = cost κ := by
  have w := (realize hκ h).2
  have k := hκ.trans_le lo
  have f := shrink_family hi (reflect (k.trans_le hi) w).1
  obtain ⟨le,v⟩ := realize k f
  exact ⟨f,le_antisymm ((least k f).2 ⟨hi,w⟩)
    ((least hκ h).2 ⟨lo.trans le,v⟩)⟩

/-- Compact closures turn a locally countable cover into a small
cofinal family of countable sets. No Kurepa hypothesis is needed here. -/
theorem space_bound (hκ : ℵ₀ < κ) (s : Spaces κ) : cost κ ≤ κ := by
  obtain ⟨X,_,⟨⟨_,_,hl⟩,hf⟩,rfl⟩ := s
  have : Infinite X := aleph0_le_mk_iff.mp hκ.le
  choose U ho hm hc using hl
  let G (B : Finset X) := ⋃ x ∈ B, U x
  have g : Covers (range G) := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨B,rfl⟩
      exact B.countable_toSet.biUnion fun x _ => hc x
    · intro a ha
      have hk := SplendidCofinal.compact_closure (hf a ha)
      obtain ⟨B,hB⟩ := hk.elim_finite_subcover U ho
        (fun x _ => mem_iUnion.mpr ⟨x,hm x⟩)
      exact ⟨_,mem_range_self B,subset_closure.trans hB⟩
  have h' : mk (range G) ∈ Sizes (mk X) := ⟨X,_,rfl,g,rfl⟩
  exact (csInf_le (OrderBot.bddBelow _) h').trans
    (mk_range_le.trans_eq (mk_finset_of_infinite X))

theorem space_weight (hκ : ℵ₀ ≤ κ) (s : Spaces κ) : Occurs κ := by
  rcases hκ.eq_or_lt with rfl|u
  · exact (correspondence le_rfl).mp Atlas461.family_countable
  have f := from_spaces s
  exact (weight_iff u).mpr ⟨f,le_antisymm (space_bound u s) (realize u f).1⟩

theorem below (hκ : ℵ₀ ≤ κ) (k : κ < limitCard) : Occurs κ :=
  space_weight hκ (below_limit hκ k)

theorem limit_unct : ℵ₀ < limitCard :=
  aleph0_lt_aleph.mpr Ordinal.omega0_pos

theorem omitted : ¬ Occurs limitCard := by
  apply no_singular limit_unct
  rw [show limitCard = aleph Ordinal.omega0 from rfl, ord_aleph,
    Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

theorem cost_weight_iff (hκ : ℵ₀ < κ) : Occurs (cost κ) ↔ Families κ := by
  have b := inflation hκ
  exact ⟨fun w => shrink_family b (reflect (hκ.trans_le b) w).1,fun h => (realize hκ h).2⟩

theorem exists_weight_iff (hκ : ℵ₀ < κ) :
    (∃ δ, κ ≤ δ ∧ Occurs δ) ↔ Families κ := by
  constructor
  · rintro ⟨δ,k,w⟩
    exact shrink_family k (reflect (hκ.trans_le k) w).1
  exact fun h => ⟨_,realize hκ h⟩

theorem cost_jump : limitCard < cost limitCard := by
  apply singular_jump limit_unct
  rw [show limitCard = aleph Ordinal.omega0 from rfl, ord_aleph,
    Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]

def Book419 := ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (Spaces κ ↔ Families κ)

theorem exact_criterion : Book419 ↔ ¬ Occurs (cost limitCard) := by
  rw [cost_weight_iff limit_unct]
  exact global_criterion

theorem weight_cutoff :
    Book419 ↔ ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (Occurs κ ↔ κ < limitCard) := by
  constructor
  · intro h κ k
    refine ⟨fun w => lt_of_not_ge fun le => ?_,below k⟩
    have b := (exists_weight_iff limit_unct).mp ⟨κ,le,w⟩
    exact no_limit_space ((h _ limit_unct.le).mpr b)
  · intro h
    apply exact_criterion.mpr
    exact fun w => cost_jump.asymm
      ((h _ (limit_unct.le.trans cost_jump.le)).mp w)

theorem first_above (h : ¬ Book419) :
    IsLeast {δ | limitCard < δ ∧ Occurs δ} (cost limitCard) := by
  have f := (cost_weight_iff limit_unct).mp (not_not.mp (mt exact_criterion.mpr h))
  have a := least limit_unct f
  exact ⟨⟨cost_jump,a.1.2⟩,fun _ e => a.2 ⟨e.1.le,e.2⟩⟩

section Reflection

open Atlas461 TopologicalSpace Topology

variable [TopologicalSpace X] [T2Space X]

/-- Every compact part of the target sees at most countably many indices.
A base must pay for a cofinal family on the index type. -/
theorem base_lower [LocallyCompactSpace X]
    (hb : OmegaBound X) (hY : ℵ₀ < mk Y)
    (r : Y → X) (hr : ∀ K : Set X, IsCompact K → (r ⁻¹' K).Countable)
    {B : Set (Set X)} (hB : IsTopologicalBasis B) : cost (mk Y) ≤ mk B := by
  let I := {U : B // IsCompact (closure U.val)}
  let V (i : I) := i.val.val
  have ho : ∀ i, IsOpen (V i) := fun i => hB.isOpen i.val.property
  have hu : ⋃ i, V i = Set.univ := by
    refine iUnion_eq_univ_iff.mpr fun x => ?_
    obtain ⟨C,hC,hx⟩ := exists_compact_mem_nhds x
    obtain ⟨U,u,hxu,hUC⟩ := hB.mem_nhds_iff.mp hx
    exact ⟨⟨⟨U,u⟩,hC.closure_of_subset hUC⟩,hxu⟩
  obtain ⟨K,hK,hcof⟩ := cofinal_compacts V ho (fun i => i.property) hu
  let f (s : Finset I) := r ⁻¹' K s
  have hf : Covers (range f) := by
    constructor
    · rintro _ ⟨s,rfl⟩
      exact hr _ (hK s)
    intro a ha
    obtain ⟨s,h⟩ := hcof _ (hb _ (ha.image r))
    exact ⟨_,mem_range_self s,fun y hy => h (subset_closure (mem_image_of_mem r hy))⟩
  have hsize : mk (range f) ∈ Sizes (mk Y) := ⟨Y,_,rfl,hf,rfl⟩
  have b : cost (mk Y) ≤ mk (Finset I) :=
    (csInf_le (OrderBot.bddBelow _) hsize).trans mk_range_le
  have : Infinite I := by
    apply aleph0_le_mk_iff.mp
    by_contra! h
    have : Countable I := mk_le_aleph0_iff.mp h.le
    exact hY.not_ge ((inflation hY).trans (b.trans mk_le_aleph0))
  rw [mk_finset_of_infinite] at b
  exact b.trans (mk_subtype_le _)

open SplendidFinite.Stage (bound_iUnion bound_union index_bound index_bdd catch_countable coherent)

omit [T2Space X] in
/-- At a fixed point of countable covering, the closure of a small
range fits in a small subfamily of any prescribed open cover. -/
theorem chart_cover [FirstCountableTopology X] (hb : OmegaBound X)
    (hk : ℵ₀ < κ) (heq : cost κ = κ) (r : Y → X) (sz : mk Y ≤ κ)
    (U : X → Set X) (hu : ∀ x, x ∈ U x) (ho : ∀ x, IsOpen (U x)) :
    ∃ I : Set X, mk I ≤ κ ∧ closure (range r) ⊆ ⋃ i : I, U i.val := by
  obtain ⟨Z,F,hZ,f,he⟩ := cost_mem κ
  rw [heq] at he
  obtain ⟨e⟩ := (le_def Y Z).mp (sz.trans_eq hZ.symm)
  let P (s : F) := r '' (e ⁻¹' s.val)
  have cp (s : F) : IsCompact (closure (P s)) :=
    hb _ (((f.1 s.val s.property).preimage e.injective).image r)
  have cover (x : X) (hx : x ∈ closure (range r)) : ∃ s : F, x ∈ closure (P s) := by
    obtain ⟨w,hw,lim⟩ := mem_closure_iff_seq_limit.mp hx
    choose v hv using hw
    obtain ⟨s,hs,sub⟩ := f.2 _ ((countable_range v).image e)
    refine ⟨⟨s,hs⟩,mem_closure_iff_seq_limit.mpr ⟨w,?_,lim⟩⟩
    intro i
    exact ⟨v i,sub (mem_image_of_mem e (mem_range_self i)),hv i⟩
  have allx : Set.univ ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hu x⟩
  choose B hB using fun s => (cp s).elim_finite_subcover U ho ((subset_univ _).trans allx)
  let I := ⋃ s : F, (B s : Set X)
  have hi : ℵ₀ ≤ κ := hk.le
  have hI : mk I ≤ κ :=
    SplendidFinite.Stage.bound_iUnion hi he.le (fun s => (B s : Set X))
      (fun s => (le_aleph0_iff_set_countable.mpr (B s).countable_toSet).trans hi)
  refine ⟨I,hI,?_⟩
  intro x hx
  obtain ⟨s,hx⟩ := cover x hx
  obtain ⟨i,hix,h⟩ := mem_iUnion₂.mp (hB s hx)
  exact mem_iUnion.mpr ⟨⟨i,mem_iUnion.mpr ⟨s,hix⟩⟩,h⟩

omit [T2Space X] in
theorem dense_upper [FirstCountableTopology X] (hc : Charted X) (hb : OmegaBound X)
    (hk : ℵ₀ < κ) (heq : cost κ = κ) (r : Y → X) (sz : mk Y ≤ κ)
    (hd : DenseRange r) : ∃ B : Set (Set X), IsTopologicalBasis B ∧ mk B ≤ κ := by
  choose U hu ho hs using hc
  obtain ⟨I,hI,cover⟩ := chart_cover hb hk heq r sz U hu ho
  let V (i : I) := U i.val
  have allV : ⋃ i, V i = Set.univ := Set.eq_univ_of_forall fun x => cover (hd x)
  have (i : I) : SecondCountableTopology (V i) := hs i.val
  let D (i : I) := image (Subtype.val : V i → X) '' countableBasis (V i)
  have b : IsTopologicalBasis (⋃ i, D i) :=
    isTopologicalBasis_of_cover (fun i => ho i.val) allV fun i => isBasis_countableBasis (V i)
  have bd := SplendidFinite.Stage.bound_iUnion hk.le hI D fun i =>
    (le_aleph0_iff_set_countable.mpr ((countable_countableBasis (V i)).image _)).trans hk.le
  exact ⟨_,b,bd⟩

omit [T2Space X] in
/-- Enlarge a small set without increasing the density bound.
The neighborhood of the original closure may itself have large cardinality. -/
theorem surround [FirstCountableTopology X] (hc : Charted X) (hb : OmegaBound X)
    (hk : ℵ₀ < κ) (heq : cost κ = κ) (A : Set X) (sz : mk A ≤ κ) :
    ∃ T : Set X, A ⊆ T ∧ mk T ≤ κ ∧ closure A ⊆ interior (closure T) := by
  choose U hu ho hs using hc
  obtain ⟨I,hI,cover⟩ := chart_cover hb hk heq (Subtype.val : A → X) sz U hu ho
  rw [Subtype.range_val] at cover
  have (i : I) : SecondCountableTopology (U i.val) := hs i.val
  choose D hd dd using fun i : I => exists_countable_dense (U i.val)
  let E (i : I) := (Subtype.val : U i.val → X) '' D i
  let T := A ∪ ⋃ i, E i
  refine ⟨T,subset_union_left,bound_union hk.le sz (bound_iUnion hk.le hI E fun i =>
    (le_aleph0_iff_set_countable.mpr ((hd i).image _)).trans hk.le),?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset ((ho _).mem_nhds hi) ?_
  intro y hy
  apply closure_mono ((subset_iUnion E i).trans (subset_union_right (s := A)))
  have h := dd i (⟨y,hy⟩ : U i.val)
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image] at h
  exact h

omit [T2Space X] in
theorem metric_part (hm : LocalMetric X) (C : Set X) : LocalMetric C := by
  intro x
  obtain ⟨U,hx,o,m⟩ := hm x.val
  let V : Set C := Subtype.val ⁻¹' U
  let f (v : V) : U := ⟨v.val.val,v.property⟩
  have he : IsEmbedding ((Subtype.val : C → X) ∘ (Subtype.val : V → C)) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have e : IsEmbedding f := IsEmbedding.of_comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun v : V => show v.val.val ∈ U from v.property)) continuous_subtype_val he
  exact ⟨_,hx,o.preimage continuous_subtype_val,e.metrizableSpace⟩

theorem closed_bounded (hb : OmegaBound X) {C : Set X} (hC : IsClosed C) :
    OmegaBound C := by
  intro a ha
  have hc := hC.isProperMap_subtypeVal.isCompact_preimage (hb _ (ha.image Subtype.val))
  exact hc.closure_of_subset fun _ hx => subset_closure (mem_image_of_mem _ hx)

omit [T2Space X] in
/-- Recursion takes place on small dense seeds, even in intervals of the
cardinal scale where a compact metrizable patch can be larger than κ. -/
theorem clopen_seed [FirstCountableTopology X] (hc : Charted X) (hb : OmegaBound X)
    (hk : ℵ₀ < κ) (heq : cost κ = κ) (A : Set X) (sz : mk A ≤ κ) :
    ∃ S : Set X, A ⊆ S ∧ mk S ≤ κ ∧ IsOpen (closure S) := by
  let ι := (Order.succ ℵ₀).ord.ToType
  have u : mk ι ≤ κ := by
    rw [show mk ι = Order.succ ℵ₀ from mk_ord_toType _]
    exact Order.succ_le_of_lt hk
  have larger (i : ι) : ∃ j, i < j := by
    by_contra! h
    have s : (Set.univ : Set ι) ⊆ {i} ∪ Iio i := fun j _ =>
      (h j).eq_or_lt.imp (fun e => e) (fun e => e)
    have b := (mk_le_mk_of_subset s).trans (bound_union le_rfl
      (le_aleph0_iff_set_countable.mpr (countable_singleton i)) (index_bound i))
    rw [mk_univ,show mk ι = Order.succ ℵ₀ from mk_ord_toType _] at b
    exact (Order.lt_succ _).not_ge b
  let P (_ : ι) (S : Set X) := A ⊆ S ∧ mk S ≤ κ
  let Q (S T : Set X) := S ⊆ T ∧ closure S ⊆ interior (closure T)
  have step : ∀ (i : ι) (f : Iio i → Set X), (∀ j, P j.val (f j)) →
      (∀ j k, j < k → Q (f j) (f k)) → ∃ T, P i T ∧ ∀ j, Q (f j) T := by
    intro i f hf _
    have b := bound_union hk.le sz
      (bound_iUnion hk.le ((index_bound i).trans hk.le) f fun j => (hf j).2)
    obtain ⟨T,h,c,o⟩ := surround hc hb hk heq _ b
    refine ⟨T,⟨subset_union_left.trans h,c⟩,?_⟩
    intro j
    have sub : f j ⊆ A ∪ ⋃ k, f k := (subset_iUnion _ j).trans subset_union_right
    exact ⟨sub.trans h,(closure_mono sub).trans o⟩
  obtain ⟨f,hf,q⟩ := coherent ∅ P Q step
  have mono : Monotone f := monotone_iff_forall_lt.mpr fun i j h => (q i j h).1
  have z : Nonempty ι := by
    apply mk_ne_zero_iff.mp
    rw [show mk ι = Order.succ ℵ₀ from mk_ord_toType _]
    exact (aleph0_pos.trans (Order.lt_succ _)).ne'
  obtain ⟨i⟩ := z
  refine ⟨⋃ j, f j,(hf i).1.trans (subset_iUnion _ i),
    bound_iUnion hk.le u f (fun j => (hf j).2),isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  obtain ⟨w,hw,lim⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨j,h⟩ := catch_countable (index_bdd le_rfl) f mono (range w)
    (countable_range w) (range_subset_iff.mpr hw)
  obtain ⟨k,jk⟩ := larger j
  have hj : x ∈ closure (f j) :=
    mem_closure_iff_seq_limit.mpr ⟨w,fun n => h (mem_range_self n),lim⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp ((q j k jk).2 hj))
    (closure_mono (subset_iUnion _ k))

/-- Clopen reflection through prescribed points, in a single ambient
space. No bound on the number of points of a chart is assumed. -/
theorem clopen_part (hm : LocalMetric X) (hb : OmegaBound X) (hw : Weight X κ)
    (hν : ℵ₀ < ν) (hle : ν ≤ κ) :
    cost ν ≤ κ ∧ ∀ A : Set X, mk A ≤ cost ν →
      ∃ C : Set X, IsClopen C ∧ closure A ⊆ C ∧ LocalMetric C ∧ OmegaBound C ∧
        Weight C (cost ν) := by
  have : LocallyCompactSpace X := local_of_metric hm hb
  have : FirstCountableTopology X := first_of_metric hm
  have w : Occurs κ := ⟨X,inferInstance,inferInstance,hb,hm,hw⟩
  have hf := (exists_weight_iff hν).mp ⟨κ,hle,w⟩
  have b := least hν hf
  have u := hν.trans_le b.1.1
  have heq := (reflect u b.1.2).2
  refine ⟨b.2 ⟨hle,w⟩,?_⟩
  intro A hA
  obtain ⟨I,f,_,hi,_,_,_,hsmall⟩ :=
    local_rep (hν.trans_le hle) hw (charts_of_metric hm)
  let Z := ν.ord.ToType
  have hz : mk Z = ν := mk_ord_toType _
  obtain ⟨e⟩ := (le_def Z I).mp (hz.trans_le (hle.trans_eq hi.symm))
  let r (z : Z) := f (e z)
  have hr : mk (range r) ≤ cost ν := mk_range_le.trans (hz.le.trans b.1.1)
  obtain ⟨S,sub,sz,ho⟩ := clopen_seed (charts_of_metric hm) hb u heq
    (A ∪ range r) (bound_union u.le hA hr)
  let C := closure S
  have hC : IsClosed C := isClosed_closure
  have hm' := metric_part hm C
  have hb' := closed_bounded hb hC
  have : LocallyCompactSpace C := hC.locallyCompactSpace
  have : FirstCountableTopology C := first_of_metric hm'
  refine ⟨C,⟨hC,ho⟩,closure_mono (subset_union_left.trans sub),hm',hb',?_⟩
  let g (z : Z) : C := ⟨r z,subset_closure (sub (Or.inr (mem_range_self _)))⟩
  have ht (K : Set C) (hc : IsCompact K) : (g ⁻¹' K).Countable := by
    apply ((hsmall _ (hc.image continuous_subtype_val)).preimage e.injective).mono
    exact fun z hz' => mem_image_of_mem (Subtype.val : C → X) (show g z ∈ K from hz')
  have lower : ∀ {B : Set (Set C)}, IsTopologicalBasis B → cost ν ≤ mk B := by
    intro B hB
    rw [← hz]
    exact base_lower hb' (hν.trans_eq hz.symm) g ht hB
  let d (x : S) : C := ⟨x.val,subset_closure x.property⟩
  have hd : DenseRange d := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← range_comp]
    change x.val ∈ closure (range (Subtype.val : S → X))
    rw [Subtype.range_val]
    exact x.property
  obtain ⟨B,hB,t⟩ := dense_upper (charts_of_metric hm') hb' u heq d sz hd
  exact ⟨⟨B,hB,le_antisymm t (lower hB)⟩,by
    rintro _ ⟨_,h,rfl⟩
    exact lower h⟩

end Reflection

end WeightReflection

/-- Exact threshold for the ground-set question, with internal clopen
realization through prescribed sets in any space of sufficient weight. -/
theorem Conjectures.BookProblems.ClopenWeightSpectrum : (by
  classical
  let wt (X : Type) [TopologicalSpace X] (κ : Cardinal.{0}) : Prop :=
    IsLeast {c | ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧ Cardinal.mk B = c} κ
  let localM (X : Type) [TopologicalSpace X] : Prop :=
    ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ TopologicalSpace.MetrizableSpace U
  let bounded (X : Type) [TopologicalSpace X] : Prop :=
    ∀ s : Set X, s.Countable → IsCompact (closure s)
  let W (κ : Cardinal.{0}) : Prop :=
    ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ bounded X ∧ localM X ∧ wt X κ
  let c (ν : Cardinal.{0}) :=
    sInf {δ | ∃ (X : Type) (G : Set (Set X)), Cardinal.mk X = ν ∧
      ((∀ s ∈ G, s.Countable) ∧ ∀ a : Set X, a.Countable → ∃ s ∈ G, a ⊆ s) ∧
      Cardinal.mk G = δ}
  let μ := Cardinal.aleph Ordinal.omega0
  let P : Prop :=
    ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
      ((∃ (X : Type) (_ : TopologicalSpace X),
        ((T3Space X ∧ CountablyCompactSpace X ∧
          ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.Countable) ∧
          ∀ s : Set X, s.Countable → (closure s).Countable) ∧ Cardinal.mk X = κ) ↔
       (∃ (Y : Type) (F : Set (Set Y)), Cardinal.mk Y = κ ∧ (∀ s ∈ F, s.Countable) ∧
          ∀ a : Set Y, a.Countable →
            (∃ s ∈ F, a ⊆ s) ∧ (Set.image (fun s => a ∩ s) F).Countable))
  exact
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] (κ ν : Cardinal.{0}),
      localM X → bounded X → wt X κ → Cardinal.aleph0 < ν → ν ≤ κ →
      c ν ≤ κ ∧ ∀ A : Set X, Cardinal.mk A ≤ c ν →
        ∃ C : Set X, IsClopen C ∧ closure A ⊆ C ∧ localM C ∧ bounded C ∧ wt C (c ν)) ∧
    (∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → κ < μ → W κ) ∧
    (¬ W μ) ∧ μ < c μ ∧
    (P ↔ (∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ → (W κ ↔ κ < μ))) ∧
    ((¬ P) → IsLeast {δ | μ < δ ∧ W δ} (c μ))) := by
  refine ⟨?_,fun _ h k => WeightReflection.below h k,WeightReflection.omitted,
    WeightReflection.cost_jump,WeightReflection.weight_cutoff,WeightReflection.first_above⟩
  intro X _ _ κ ν hm hb hw hν hle
  exact WeightReflection.clopen_part hm hb hw hν hle
