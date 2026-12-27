import Conjectures.MathEncyclopedia.TreeOrientationAntiSidorenko.Base

section
section
noncomputable section
namespace Arbor

def Shape.Bare : Shape → Prop
  | .node n c => Even n ∧ ∀ i, (c i).Bare

@[simp] theorem Shape.bare_node {n : ℕ} {c : Fin n → Shape} :
    (Shape.node n c).Bare ↔ Even n ∧ ∀ i, (c i).Bare := Iff.rfl

end Arbor
end
end

section
namespace Arbor

def Shape.Thin : Shape → Prop
  | .node n c => (Odd n → ∀ i j, ¬(c i).Bare → ¬(c j).Bare → i=j) ∧ ∀ i, (c i).Thin

@[simp] theorem Shape.thin_node {n : ℕ} {c : Fin n → Shape} :
    (Shape.node n c).Thin ↔
      (Odd n → ∀ i j, ¬(c i).Bare → ¬(c j).Bare → i=j) ∧ ∀ i, (c i).Thin := by
  rw [Thin]

end Arbor
end

section
noncomputable section

namespace Arbor

theorem avg_holds {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (D : V → V → Prop) (A : W → W → Prop) (m : ℕ) :
    (by classical exact avg (fun f : V → W =>
       if Holds D A f then (2 : ℝ)^m else 0)) =
    ((Set.ncard {f : V → W | Holds D A f} : ℝ) / (Fintype.card W : ℝ)^Fintype.card V) *
        (2 : ℝ)^m := by
  classical
  have hcard : ({f : V → W | Holds D A f} : Set (V → W)) =
      ((Finset.univ.filter (Holds D A)) : Set (V → W)) := by
    ext f
    simp
  rw [avg, hcard, Set.ncard_coe_finset, Fintype.card_fun, Nat.cast_pow,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]

theorem count_bound {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (D : V → V → Prop) (A : W → W → Prop) (m : ℕ)
    (h : (by classical exact avg (fun f : V → W =>
       if Holds D A f then (2 : ℝ)^m else 0)) ≤ (1 : ℝ)) :
    (Set.ncard {f : V → W | ∀ i j, D i j → A (f i) (f j)} : ℝ) /
      (Fintype.card W : ℝ)^Fintype.card V ≤ (1/2 : ℝ)^m := by
  rw [avg_holds] at h
  rw [div_pow, one_pow]
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)).2 h

theorem skew_switch {W : Type*} (A : W → W → Prop) (x y : W) :
    skew A x y = -(skew A y x) := by
  classical
  simp [skew]

theorem skew_one {W : Type*} (A : W → W → Prop)
    (ha : ∀ x, ¬ A x x) (ht : ∀ x y, x ≠ y → (A x y ↔ ¬ A y x))
    {x y : W} (h : A x y) : skew A x y = 1 := by
  classical
  have ne : x ≠ y := fun e => ha y (e ▸ h)
  have hs := (ht x y ne).mp h
  simp [skew, h, hs]

theorem skew_range {W : Type*} (A : W → W → Prop) (x y : W) :
    |skew A x y| ≤ 1 := by
  classical
  unfold skew
  split_ifs <;> norm_num

end Arbor
end
end

section
noncomputable section
namespace Arbor.Split

open Finset SimpleGraph

variable {V : Type*} {T : SimpleGraph V} {S : Finset V} {r u v x y : V}

def Stable (T : SimpleGraph V) (S : Finset V) (p : V → Prop) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → (p x ↔ p y)

def Linked (T : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  ∀ p, Stable T S p → (p x ↔ p y)

lemma linked_refl (T : SimpleGraph V) (S : Finset V) (x : V) : Linked T S x x :=
  fun _ _ => Iff.rfl

lemma Linked.symm (h : Linked T S x y) : Linked T S y x :=
  fun p hp => (h p hp).symm

lemma Linked.trans (h : Linked T S u v) (k : Linked T S v x) : Linked T S u x :=
  fun p hp => (h p hp).trans (k p hp)

lemma linked_adj (hx : x ∈ S) (hy : y ∈ S) (h : T.Adj x y) : Linked T S x y :=
  fun _ hp => hp _ hx _ hy h

lemma linked_univ [Fintype V] (ht : T.Connected) (r x : V) : Linked T univ r x := by
  intro p hp
  obtain ⟨w⟩ := ht r x
  induction w with
  | nil => exact Iff.rfl
  | cons h _ ih => exact (hp _ (mem_univ _) _ (mem_univ _) h).trans ih

def part (T : SimpleGraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact S.filter (Linked T S u)

lemma mem_part : x ∈ part T S u ↔ x ∈ S ∧ Linked T S u x := by
  classical
  exact mem_filter

lemma part_self (T : SimpleGraph V) (hu : u ∈ S) : u ∈ part T S u :=
  mem_part.mpr ⟨hu, linked_refl T S u⟩

lemma part_step (hx : x ∈ part T S u) (hy : y ∈ S) (hxy : T.Adj x y) :
    y ∈ part T S u := by
  obtain ⟨hx',h⟩ := mem_part.mp hx
  exact mem_part.mpr ⟨hy,h.trans (linked_adj hx' hy hxy)⟩

lemma linked_part (hu : u ∈ S) (hx : x ∈ part T S u) :
    Linked T (part T S u) u x := by
  intro p hp
  let q (y : V) : Prop := y ∈ part T S u ∧ p y
  have hh : Stable T S q := by
    intro a ha b hb hab
    constructor
    · rintro ⟨h₁,hp₁⟩
      have h₂ := part_step h₁ hb hab
      exact ⟨h₂,(hp a h₁ b h₂ hab).mp hp₁⟩
    · rintro ⟨h₂,hp₂⟩
      have h₁ := part_step h₂ ha hab.symm
      exact ⟨h₁,(hp a h₁ b h₂ hab).mpr hp₂⟩
  simpa only [q, part_self T hu, hx, true_and] using (mem_part.mp hx).2 q hh

variable [DecidableEq V]

lemma linked_neighbors (ht : T.IsAcyclic) (hu : T.Adj r u) (hv : T.Adj r v)
    (h : Linked T (S.erase r) u v) : u = v := by
  by_contra hne
  let G := T.deleteEdges {s(r,v)}
  have hgu : G.Adj r u := by
    simp [G, hu, hne, hv.ne]
  have hs : Stable T (S.erase r) (G.Reachable r) := by
    intro a ha b hb hab
    have h₁ := (mem_erase.mp ha).1
    have h₂ := (mem_erase.mp hb).1
    have hg : G.Adj a b := by simp [G, hab, h₁, h₂]
    exact ⟨fun h' => h'.trans hg.reachable, fun h' => h'.trans hg.symm.reachable⟩
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp ht hv
  exact (isBridge_iff.mp bridge) ((h _ hs).mp hgu.reachable)

lemma covers (hc : ∀ x ∈ S, Linked T S r x) (hx : x ∈ S) (hxr : x ≠ r) :
    ∃ u ∈ S, T.Adj r u ∧ x ∈ part T (S.erase r) u := by
  let p (a : V) : Prop := a = r ∨ ∃ u ∈ S, T.Adj r u ∧ a ∈ part T (S.erase r) u
  have move (a b : V) (hb : b ∈ S) (hab : T.Adj a b) : p a → p b := by
    by_cases he : b = r
    · exact fun _ => Or.inl he
    have hb' : b ∈ S.erase r := mem_erase.mpr ⟨he,hb⟩
    rintro (rfl|⟨w,hw,hadj,ha⟩)
    · exact Or.inr ⟨b,hb,hab,part_self T hb'⟩
    · exact Or.inr ⟨w,hw,hadj,part_step ha hb' hab⟩
  have hs : Stable T S p := fun a ha b hb h => ⟨move a b hb h, move b a ha h.symm⟩
  exact ((hc x hx p hs).mp (Or.inl rfl)).resolve_left hxr

end Arbor.Split
end
end

section
noncomputable section
namespace Arbor

open Finset

variable {V : Type*} [DecidableEq V] {T : SimpleGraph V}

theorem Layout.card_eq {t : Shape} {r : V} {S : Finset V} (h : Layout T t r S) :
    t.edges + 1 = S.card := by
  induction h with
  | @node n c r S u B hr hu ha hb hd hc he hn sub ih =>
    have hp : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint B :=
      fun i _ j _ hij => hd i j hij
    have heq : univ.biUnion B = S.erase r := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
        exact mem_erase.mpr ⟨fun e => ha i (e ▸ hi), hb i hi⟩
      · intro hx
        obtain ⟨hne,hm⟩ := mem_erase.mp hx
        obtain ⟨i,hi⟩ := hc x hm hne
        exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    calc
      (Shape.node n c).edges + 1 = (∑ i, ((c i).edges + 1)) + 1 := by
        simp [Shape.edges, sum_add_distrib, Nat.add_comm]
      _ = (∑ i, (B i).card) + 1 := by simp_rw [ih]
      _ = S.card := by
        rw [← card_biUnion hp, heq, card_erase_of_mem hr]
        exact Nat.sub_add_cancel (card_pos.mpr ⟨r,hr⟩)

namespace Split

lemma build (ht : T.IsAcyclic) (k : ℕ) (S : Finset V) (hS : S.card ≤ k)
    (r : V) (hr : r ∈ S) (hc : ∀ x ∈ S, Linked T S r x) :
    ∃ t : Shape, Layout T t r S := by
  classical
  induction k generalizing S r with
  | zero =>
    have h := card_pos.mpr ⟨r,hr⟩
    omega
  | succ k ih =>
    let A := S.filter (T.Adj r)
    let n := A.card
    let e : Fin n ≃ ↥A := A.equivFin.symm
    let u (i : Fin n) : V := (e i).val
    let B (i : Fin n) := part T (S.erase r) (u i)
    have hA (i) : u i ∈ S ∧ T.Adj r (u i) := mem_filter.mp (e i).property
    have hU (i) : u i ∈ S.erase r := mem_erase.mpr ⟨(hA i).2.ne.symm,(hA i).1⟩
    have hu (i) : u i ∈ B i := part_self T (hU i)
    have hs (i) : B i ⊆ S.erase r := fun _ hx => (mem_part.mp hx).1
    have sep (i j : Fin n) (hij : i ≠ j) : ¬ Linked T (S.erase r) (u i) (u j) := by
      intro h
      exact hij (e.injective (Subtype.ext (linked_neighbors ht (hA i).2 (hA j).2 h)))
    have sub (i : Fin n) : ∃ t : Shape, Layout T t (u i) (B i) := by
      have hk := card_le_card (hs i)
      rw [card_erase_of_mem hr] at hk
      exact ih (B i) (by omega) (u i) (hu i) (fun _ hx => linked_part (hU i) hx)
    choose c hsub using sub
    refine ⟨Shape.node n c, Layout.node u B hr hu ?_ ?_ ?_ ?_ ?_ ?_ hsub⟩
    · exact fun i h => notMem_erase r S (hs i h)
    · exact fun i => (hs i).trans (erase_subset _ _)
    · intro i j hij
      refine disjoint_left.mpr fun x hx hy => ?_
      exact sep i j hij ((mem_part.mp hx).2.trans (mem_part.mp hy).2.symm)
    · intro x hx hne
      obtain ⟨v,hv,hadj,hm⟩ := covers hc hx hne
      let w : ↥A := ⟨v,mem_filter.mpr ⟨hv,hadj⟩⟩
      refine ⟨e.symm w, ?_⟩
      have eq : u (e.symm w) = v := congrArg Subtype.val (e.apply_symm_apply w)
      unfold B
      rw [eq]
      exact hm
    · intro i x hx
      exact ⟨fun ha => linked_neighbors ht ha (hA i).2 (mem_part.mp hx).2.symm,
        fun he => he.symm ▸ (hA i).2⟩
    · intro i j hij x hx y hy hxy
      have h₁ := (mem_part.mp hx).2
      have h₂ := (mem_part.mp hy).2
      exact sep i j hij ((h₁.trans (linked_adj (hs i hx) (hs j hy) hxy)).trans h₂.symm)

end Split

theorem layout_exists {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree) (r : V) :
    ∃ t : Shape, Layout T t r Finset.univ ∧ t.edges = T.edgeFinset.card := by
  obtain ⟨t,h⟩ := Split.build ht.isAcyclic univ.card univ le_rfl r (mem_univ _)
    (fun x _ => Split.linked_univ ht.connected r x)
  refine ⟨t,h,?_⟩
  have hc := h.card_eq
  rw [card_univ] at hc
  exact Nat.add_right_cancel (hc.trans ht.card_edgeFinset.symm)

end Arbor
end
end

section
noncomputable section
open Finset
namespace Arbor

private theorem factor_avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    avg (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

private theorem factor_avg_mul {X : Type*} [Fintype X] (c : ℝ) (f : X → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

private theorem factor_avg_pair {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X × Y → ℝ) : avg f = avg (fun y => avg (fun x => f (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← sum_div,
    div_mul_eq_div_div]

private theorem factor_avg_perm {X : Type*} [Fintype X] (e : Equiv.Perm X)
    (f : X → ℝ) : avg f = avg (fun x => f (e x)) := by
  exact congrArg (· / (Fintype.card X:ℝ)) (Equiv.sum_comp e f).symm

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [Nonempty W]

private def factor_block (S : Finset V) (z : (V → W) × (V → W)) :
    (V → W) × (V → W) :=
  (fun v => if v ∈ S then z.2 v else z.1 v,
   fun v => if v ∈ S then z.1 v else z.2 v)

omit [Fintype V] [Fintype W] [Nonempty W] in
private theorem factor_block_inv (S : Finset V) :
    Function.Involutive (factor_block (W:=W) S) := by
  intro z
  apply Prod.ext <;> funext v <;> by_cases h : v ∈ S <;> simp [factor_block,h]

private theorem factor_pair (S : Finset V) (g h : (V → W) → ℝ) (hg : Depends S g)
    (hh : ∀ f k, (∀ v, v ∉ S → f v = k v) → h f = h k) :
    avg (fun f => g f * h f) = avg g * avg h := by
  let e : Equiv.Perm ((V → W) × (V → W)) :=
    ⟨factor_block S, factor_block S, factor_block_inv S, factor_block_inv S⟩
  let t : (V → W) × (V → W) → ℝ := fun z => g z.1 * h z.1
  have he : (fun z => t (e z)) = fun z => g z.2 * h z.1 := by
    funext z
    change g (factor_block S z).1 * h (factor_block S z).1 = _
    rw [hg _ z.2 (fun v hv => by simp [factor_block,hv]),
        hh _ z.1 (fun v hv => by simp [factor_block,hv])]
  have ht : avg t = avg (fun f => g f * h f) := by
    rw [factor_avg_pair]
    exact factor_avg_const (X:=V → W) (avg (fun f => g f * h f))
  rw [← ht, factor_avg_perm e t, he, factor_avg_pair]
  simp only [factor_avg_mul]
  unfold avg
  rw [← sum_mul]
  ring

private theorem factor_prod {n : ℕ} (B : Fin n → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (g : Fin n → (V → W) → ℝ) (hg : ∀ i, Depends (B i) (g i)) (s : Finset (Fin n)) :
    avg (fun f => ∏ i ∈ s, g i f) = ∏ i ∈ s, avg (g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, factor_avg_const]
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    rw [← ih]
    refine factor_pair (B i) _ _ (hg i) ?_
    intro f k he
    refine prod_congr rfl fun j hj => hg j _ _ ?_
    intro v hv
    exact he v (fun h => disjoint_left.mp (hd i j (fun h => hi (h ▸ hj))) h hv)

private def factor_root (r : V) (z : (V → W) × W) : (V → W) × W :=
  (fun v => if v = r then z.2 else z.1 v, z.1 r)

omit [Fintype V] [Fintype W] [Nonempty W] in
private theorem factor_root_inv (r : V) :
    Function.Involutive (factor_root (W:=W) r) := by
  intro z
  apply Prod.ext
  · funext v
    by_cases h : v = r <;> simp [factor_root,h]
  · simp [factor_root]

theorem avg_factor {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [Nonempty W] {n : ℕ} {r : V} (B : Fin n → Finset V)
    (ha : ∀ i, r ∉ B i) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (g : Fin n → W → (V → W) → ℝ) (hg : ∀ i x, Depends (B i) (g i x))
    (w : W → ℝ) :
    avg (fun f : V → W => w (f r) * ∏ i, g i (f r) f) =
    avg (fun x => w x * ∏ i, avg (g i x)) := by
  let e : Equiv.Perm ((V → W) × W) :=
    ⟨factor_root r, factor_root r, factor_root_inv r, factor_root_inv r⟩
  let t : (V → W) × W → ℝ := fun z => w (z.1 r) * ∏ i, g i (z.1 r) z.1
  have he : (fun z => t (e z)) = fun z => w z.2 * ∏ i, g i z.2 z.1 := by
    funext z
    change w ((factor_root r z).1 r) * ∏ i, g i ((factor_root r z).1 r) (factor_root r z).1 = _
    rw [show (factor_root r z).1 r = z.2 by simp [factor_root]]
    refine congrArg (w z.2 * ·) (prod_congr rfl fun i _ => hg i z.2 _ _ ?_)
    intro v hv
    have hn : v ≠ r := fun h => ha i (h ▸ hv)
    simp [factor_root,hn]
  have ht : avg t = avg (fun f : V → W => w (f r) * ∏ i, g i (f r) f) := by
    rw [factor_avg_pair]
    exact factor_avg_const (X:=W) (avg (fun f : V → W => w (f r) * ∏ i, g i (f r) f))
  rw [← ht, factor_avg_perm e t, he, factor_avg_pair]
  apply congrArg avg
  funext x
  dsimp only
  rw [factor_avg_mul (w x) (fun f : V → W => ∏ i, g i x f)]
  exact congrArg (w x * ·) (factor_prod B hd (fun i => g i x) (fun i => hg i x) univ)

end Arbor
end
end

section
noncomputable section
open Finset
open scoped Classical
namespace Arbor

namespace Bridge

variable {V W : Type*} {n : ℕ}

private def join (r : V) (u : Fin n → V) (dir : Fin n → Bool)
    (D : Fin n → V → V → Prop) (x y : V) : Prop :=
  (∃ i, D i x y) ∨ (∃ i, dir i = true ∧ x = r ∧ y = u i) ∨
    (∃ i, dir i = false ∧ x = u i ∧ y = r)

private lemma join_respects {T : SimpleGraph V} {r : V} {S : Finset V}
    {u : Fin n → V} {B : Fin n → Finset V}
    (hr : r ∈ S) (hu : ∀ i, u i ∈ B i) (ha : ∀ i, r ∉ B i)
    (hb : ∀ i, B i ⊆ S)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ x ∈ S, x ≠ r → ∃ i, x ∈ B i)
    (he : ∀ i, ∀ x ∈ B i, T.Adj r x ↔ x = u i)
    (hn : ∀ i j, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬ T.Adj x y)
    (dir : Fin n → Bool) (D : Fin n → V → V → Prop)
    (hD : ∀ i, Respects T (B i) (D i)) :
    Respects T S (join r u dir D) := by
  have oneBlock {i j : Fin n} {x : V} (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    by_contra h
    exact disjoint_left.mp (hd i j h) hi hj
  have notRoot {i : Fin n} {x : V} (hx : x ∈ B i) : x ≠ r :=
    fun eq => ha i (eq ▸ hx)
  have inj : Function.Injective u := by
    intro i j hij
    exact oneBlock (hu i) (hij.symm ▸ hu j)
  have ru (i : Fin n) : T.Adj r (u i) := (he i _ (hu i)).mpr rfl
  have out (i : Fin n) : join r u dir D r (u i) ↔ dir i = true := by
    constructor
    · rintro (⟨j,h⟩ | ⟨j,h,_,hij⟩ | ⟨j,_,_,h⟩)
      · exact (ha j ((hD j).1 _ _ h).1).elim
      · exact inj hij ▸ h
      · exact (notRoot (hu i) h).elim
    exact fun h => Or.inr (Or.inl ⟨i,h,rfl,rfl⟩)
  have inn (i : Fin n) : join r u dir D (u i) r ↔ dir i = false := by
    constructor
    · rintro (⟨j,h⟩ | ⟨j,_,h,_⟩ | ⟨j,h,hij,_⟩)
      · exact (ha j ((hD j).1 _ _ h).2.1).elim
      · exact (notRoot (hu i) h).elim
      · exact inj hij ▸ h
    exact fun h => Or.inr (Or.inr ⟨i,h,rfl,rfl⟩)
  have inside (i : Fin n) {x y : V} (hx : x ∈ B i) (hy : y ∈ B i) :
      join r u dir D x y ↔ D i x y := by
    constructor
    · rintro (⟨j,h⟩ | ⟨_,_,h,_⟩ | ⟨_,_,_,h⟩)
      · have hij := oneBlock hx ((hD j).1 _ _ h).1
        exact hij ▸ h
      · exact (notRoot hx h).elim
      · exact (notRoot hy h).elim
    exact fun h => Or.inl ⟨i,h⟩
  constructor
  · intro x y h
    rcases h with ⟨i,h⟩ | ⟨i,_,rfl,rfl⟩ | ⟨i,_,rfl,rfl⟩
    · obtain ⟨hx,hy,hxy⟩ := (hD i).1 _ _ h
      exact ⟨hb _ hx, hb _ hy, hxy⟩
    · exact ⟨hr,hb _ (hu i),ru i⟩
    · exact ⟨hb _ (hu i),hr,(ru i).symm⟩
  intro x hx y hy hxy
  by_cases ex : x = r
  · subst x
    obtain ⟨i,hi⟩ := hc y hy hxy.ne'
    rw [(he i _ hi).mp hxy, out, inn]
    cases dir i <;> simp
  by_cases ey : y = r
  · subst y
    obtain ⟨i,hi⟩ := hc x hx hxy.ne
    rw [(he i _ hi).mp hxy.symm, inn, out]
    cases dir i <;> simp
  obtain ⟨i,hi⟩ := hc x hx ex
  obtain ⟨j,hj⟩ := hc y hy ey
  have eq : i = j := by
    by_contra h
    exact hn i j h _ hi _ hj hxy
  subst j
  rw [inside i hi hj, inside i hj hi]
  exact (hD i).2 _ hi _ hj hxy

private def countWeight (D : V → V → Prop) (A : W → W → Prop) (t : Shape) (f : V → W) : ℝ :=
  if Holds D A f then (2:ℝ)^t.edges else 0

private def factor (A : W → W → Prop) (d : Bool) (x y : W) : ℝ :=
  1 + if d then skew A x y else skew A y x

private lemma factor_nonneg (A : W → W → Prop) (d : Bool) (x y : W) :
    0 ≤ factor A d x y := by
  unfold factor skew
  split_ifs <;> norm_num

private lemma factor_exact (A : W → W → Prop) (hloop : ∀ x, ¬A x x)
    (ht : ∀ x y, x ≠ y → (A x y ↔ ¬A y x)) {x y : W} (h : A x y) :
    1 + skew A x y = 2 := by
  have hxy : x ≠ y := by
    rintro rfl
    exact hloop x h
  simp [skew,h,(ht x y hxy).mp h]
  norm_num

private lemma child_nonneg (t : Shape) (D : V → V → Prop) (A : W → W → Prop)
    (d : Bool) (r : V) (x : W) (f : V → W) :
    0 ≤ factor A d x (f r) * countWeight D A t f := by
  apply mul_nonneg (factor_nonneg _ _ _ _)
  unfold countWeight
  split <;> positivity

private lemma child_dep {T : SimpleGraph V} {S : Finset V} {r : V} {D : V → V → Prop}
    (hr : r ∈ S) (hD : Respects T S D) (A : W → W → Prop) (d : Bool) (t : Shape) (x : W) :
    Depends S (fun f => factor A d x (f r) * countWeight D A t f) := by
  intro f g hfg
  have he : Holds D A f ↔ Holds D A g := by
    constructor
    · intro h u v huv
      obtain ⟨hu,hv,_⟩ := hD.1 _ _ huv
      rw [← hfg u hu, ← hfg v hv]
      exact h u v huv
    · intro h u v huv
      obtain ⟨hu,hv,_⟩ := hD.1 _ _ huv
      rw [hfg u hu, hfg v hv]
      exact h u v huv
  simp only [countWeight, hfg r hr, he]

private lemma pointwise (r : V) (u : Fin n → V) (dir : Fin n → Bool)
    (D : Fin n → V → V → Prop) (c : Fin n → Shape) (A : W → W → Prop)
    (hloop : ∀ x, ¬A x x) (ht : ∀ x y, x ≠ y → (A x y ↔ ¬A y x)) (f : V → W) :
    countWeight (join r u dir D) A (.node n c) f ≤
      ∏ i, factor A (dir i) (f r) (f (u i)) * countWeight (D i) A (c i) f := by
  by_cases h : Holds (join r u dir D) A f
  · have hd (i : Fin n) : Holds (D i) A f :=
      fun x y hxy => h x y (Or.inl ⟨i,hxy⟩)
    have hm (i : Fin n) : factor A (dir i) (f r) (f (u i)) = 2 := by
      unfold factor
      cases e : dir i with
      | false =>
        simpa using factor_exact A hloop ht (h (u i) r (Or.inr (Or.inr ⟨i,e,rfl,rfl⟩)))
      | true =>
        simpa using factor_exact A hloop ht (h r (u i) (Or.inr (Or.inl ⟨i,e,rfl,rfl⟩)))
    simp only [countWeight, ite_eq_left h, ite_eq_left (hd _), hm, Shape.edges,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, pow_add, le_refl]
  · rw [countWeight, ite_eq_right h]
    exact prod_nonneg fun i _ => child_nonneg (c i) _ _ _ _ _ _

private lemma avg_le {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private lemma avg_nn {X : Type*} [Fintype X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ avg f := by
  exact div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

end Bridge

theorem layout_bound {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {r : V} {S : Finset V} {t : Shape}
    (h : Layout T t r S) (u : Signed) (hu : u.shape = t) :
    ∃ D : V → V → Prop, Respects T S D ∧
    ∀ (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W]
      (A : W → W → Prop), (∀ x, ¬A x x) →
      (∀ x y, x ≠ y → (A x y ↔ ¬A y x)) →
      ∀ w : W → ℝ, (∀ x, 0 ≤ w x) →
      (by classical exact avg (fun f : V → W =>
          w (f r) * (if Holds D A f then (2:ℝ)^t.edges else 0))) ≤
      avg (fun x => w x * msg (skew A) u x) := by
  induction h generalizing u with
  | @node n c r S v B hr hv ha hb hd hc he hn sub ih =>
    cases u with
    | node m dir child =>
      rw [Signed.shape] at hu
      cases hu
      choose D hD hineq using fun i => ih i (child i) rfl
      refine ⟨Bridge.join r v dir D, Bridge.join_respects hr hv ha hb hd hc he hn dir D hD, ?_⟩
      intro W _ _ _ A hloop ht w hw
      let g (i : Fin n) (x : W) (f : V → W) :=
        Bridge.factor A (dir i) x (f (v i)) *
          Bridge.countWeight (D i) A (child i).shape f
      have hg : ∀ i x, Depends (B i) (g i x) :=
        fun i x => Bridge.child_dep (hv i) (hD i) A (dir i) (child i).shape x
      refine le_trans ?_ ((avg_factor B ha hd g hg w).le.trans ?_)
      · refine Bridge.avg_le (fun f => mul_le_mul_of_nonneg_left ?_ (hw (f r)))
        exact Bridge.pointwise r v dir D (fun i => (child i).shape) A hloop ht f
      · refine Bridge.avg_le (fun x => mul_le_mul_of_nonneg_left ?_ (hw x))
        rw [msg]
        apply prod_le_prod₀
        · intro i _
          exact Bridge.avg_nn (fun f =>
            Bridge.child_nonneg (child i).shape (D i) A (dir i) (v i) x f)
        · intro i _
          exact hineq i W A hloop ht (Bridge.factor A (dir i) x)
            (fun y => Bridge.factor_nonneg A (dir i) x y)

end Arbor
end
end

section
noncomputable section

namespace Arbor

universe u v

def Good (s : Signed) : Prop :=
  ∀ (W : Type v) [Fintype W] [DecidableEq W] [Nonempty W] (A : W → W → Prop),
    (∀ x, ¬ A x x) → (∀ x y, x ≠ y → (A x y ↔ ¬ A y x)) →
    avg (msg (skew A) s) ≤ 1

def Goal {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  ∃ D : V → V → Prop, ((∀ x y, D x y → T.Adj x y) ∧
    (∀ x y, T.Adj x y → (D x y ↔ ¬ D y x))) ∧
    ∀ (W : Type v) [Fintype W] [DecidableEq W] [Nonempty W] (A : W → W → Prop),
    (∀ x, ¬ A x x) → (∀ x y, x ≠ y → (A x y ↔ ¬ A y x)) →
    (Set.ncard {f : V → W | ∀ x y, D x y → A (f x) (f y)} : ℝ) /
      (Fintype.card W : ℝ)^Fintype.card V ≤ (1/2 : ℝ)^T.edgeFinset.card

theorem goal_of_signed {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {r : V} (s : Signed)
    (hl : Layout T s.shape r Finset.univ) (he : s.shape.edges = T.edgeFinset.card)
    (hs : Good.{v} s) : Goal.{u,v} T := by
  classical
  obtain ⟨D, hD, h⟩ := layout_bound.{u,v} hl s rfl
  refine ⟨D, ⟨(fun x y e => (hD.1 x y e).2.2),
    fun x y => hD.2 x (Finset.mem_univ x) y (Finset.mem_univ y)⟩, ?_⟩
  intro W _ _ _ A ha ht
  have hv := h W A ha ht (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul, he] at hv
  exact count_bound D A _ (hv.trans (hs W A ha ht))

theorem goal_of_shapes {V : Type u} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree)
    (hs : ∀ t : Shape, ∃ s : Signed, s.shape = t ∧ Good.{v} s) : Goal.{u,v} T := by
  obtain ⟨r⟩ := ht.connected.nonempty
  obtain ⟨t, hl, he⟩ := layout_exists T ht r
  obtain ⟨s, hst, hgood⟩ := hs t
  subst t
  exact goal_of_signed T s hl he hgood

end Arbor
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W]

def act (K : W → W → ℝ) (f : W → ℝ) (x : W) : ℝ :=
  avg (fun y => K x y * f y)

def dot (f g : W → ℝ) : ℝ := avg (fun x => f x * g x)

theorem spe_avg_congr {f g : W → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

theorem spe_avg_mono {f g : W → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem spe_avg_nn {f : W → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg (fun x _ => h x)) (Nat.cast_nonneg _)

theorem spe_avg_const [Nonempty W] (c : ℝ) : avg (fun _ : W => c) = c := by
  have hn : (Fintype.card W:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem spe_avg_add (f g : W → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem spe_avg_sub (f g : W → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem spe_avg_neg (f : W → ℝ) : avg (fun x => - f x) = -avg f := by
  simp only [avg, Finset.sum_neg_distrib, neg_div]

theorem spe_avg_smul (c : ℝ) (f : W → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

theorem spe_avg_mul (f : W → ℝ) (c : ℝ) :
    avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem spe_avg_swap {V : Type*} [Fintype V] (f : W → V → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_right_comm]

theorem spe_avg_prod {V : Type*} [Fintype V] (f : W × V → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm (Fintype.card V:ℝ)]

theorem dot_comm (f g : W → ℝ) : dot f g = dot g f := by
  exact spe_avg_congr (fun _ => mul_comm _ _)

theorem dot_self (f : W → ℝ) : dot f f = avg (fun x => (f x)^2) := by
  simp only [dot, sq]

theorem dot_nn (f : W → ℝ) : 0 ≤ dot f f := by
  rw [dot_self]
  exact spe_avg_nn fun _ => sq_nonneg _

theorem dot_sub (f g h : W → ℝ) :
    dot (fun x => f x - g x) h = dot f h - dot g h := by
  simp only [dot, sub_mul, spe_avg_sub]

theorem dot_add (f g h : W → ℝ) :
    dot (fun x => f x + g x) h = dot f h + dot g h := by
  simp only [dot, add_mul, spe_avg_add]

theorem dot_smul (c : ℝ) (f g : W → ℝ) :
    dot (fun x => c * f x) g = c * dot f g := by
  simp only [dot, mul_assoc, spe_avg_smul]

theorem dot_sub_right (f g h : W → ℝ) :
    dot f (fun x => g x - h x) = dot f g - dot f h := by
  simp only [dot, mul_sub, spe_avg_sub]

theorem dot_smul_right (c : ℝ) (f g : W → ℝ) :
    dot f (fun x => c * g x) = c * dot f g := by
  rw [dot_comm, dot_smul, dot_comm f g]

theorem dot_cauchy (f g : W → ℝ) : (dot f g)^2 ≤ dot f f * dot g g := by
  by_cases h0 : dot f f = 0
  · have hv : ∀ x, f x = 0 := by
      by_cases hn : Nonempty W
      · have hn0 : (Fintype.card W:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        rw [dot_self, avg] at h0
        have hs := (div_eq_zero_iff.mp h0).resolve_right hn0
        have hf := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i))).mp hs
        exact fun x => sq_eq_zero_iff.mp (hf x (Finset.mem_univ _))
      exact fun x => False.elim (hn ⟨x⟩)
    simp [dot, avg, hv]
  have hp := lt_of_le_of_ne (dot_nn f) (Ne.symm h0)
  have h := dot_nn (fun x => dot f f * g x - dot f g * f x)
  simp only [dot_sub, dot_sub_right, dot_smul, dot_smul_right, dot_comm g f] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [h]

omit [Fintype W] in
theorem skew_swap (A : W → W → Prop) (x y : W) : skew A x y = -skew A y x := by
  classical
  unfold skew
  ring

omit [Fintype W] in
theorem skew_cases (A : W → W → Prop) (x y : W) :
    skew A x y = 0 ∨ skew A x y = 1 ∨ skew A x y = -1 := by
  classical
  by_cases h : A x y <;> by_cases h' : A y x <;> simp [skew, h, h']

theorem dot_act (K : W → W → ℝ) (f g : W → ℝ) :
    dot (act K f) g = dot f (act (fun x y => K y x) g) := by
  unfold dot act
  simp only [← spe_avg_mul, ← spe_avg_smul]
  rw [spe_avg_swap (fun x y => K x y * f y * g x)]
  exact spe_avg_congr fun _ => spe_avg_congr fun _ => by ring

theorem dot_act_skew (A : W → W → Prop) (f g : W → ℝ) :
    dot (act (skew A) f) g = -dot f (act (skew A) g) := by
  rw [dot_act]
  unfold dot act
  rw [← spe_avg_neg]
  apply spe_avg_congr
  intro x
  rw [← mul_neg, ← spe_avg_neg]
  congr 1
  exact spe_avg_congr fun y => by rw [show (fun x y => skew A y x) x y = -skew A x y from skew_swap A y x, neg_mul]

theorem dot_act_self_zero (A : W → W → Prop) (f : W → ℝ) :
    dot f (act (skew A) f) = 0 := by
  have h := dot_act_skew A f f
  rw [dot_comm _ f] at h
  linarith

omit [Fintype W] in
theorem skew_abs_le (A : W → W → Prop) (x y : W) : |skew A x y| ≤ 1 := by
  rcases skew_cases A x y with h|h|h <;> simp [h]

theorem dot_add_right (f g h : W → ℝ) :
    dot f (fun x => g x + h x) = dot f g + dot f h := by
  simp only [dot, mul_add, spe_avg_add]

theorem act_add (K : W → W → ℝ) (f g : W → ℝ) (x : W) :
    act K (fun y => f y + g y) x = act K f x + act K g x := by
  simp only [act, mul_add, spe_avg_add]

theorem act_sub (K : W → W → ℝ) (f g : W → ℝ) (x : W) :
    act K (fun y => f y - g y) x = act K f x - act K g x := by
  simp only [act, mul_sub, spe_avg_sub]

theorem act_smul (K : W → W → ℝ) (c : ℝ) (f : W → ℝ) (x : W) :
    act K (fun y => c * f y) x = c * act K f x :=
  dot_smul_right c (K x) f

theorem act_point_sq_le [Nonempty W] (A : W → W → Prop) (f : W → ℝ) (x : W) :
    (act (skew A) f x)^2 ≤ dot f f := by
  have hrow : dot (skew A x) (skew A x) ≤ 1 := by
    rw [dot_self, ← spe_avg_const (W := W) 1]
    apply spe_avg_mono
    intro y
    rcases skew_cases A x y with h|h|h <;> simp [h]
  exact (dot_cauchy _ f).trans (mul_le_of_le_one_left (dot_nn f) hrow)

theorem step_true (K : W → W → ℝ) (f : W → ℝ) (x : W) :
    step K true f x = avg f + act K f x := by
  simp only [step, act, ite_true, add_mul, one_mul, spe_avg_add]

theorem step_false_skew (A : W → W → Prop) (f : W → ℝ) (x : W) :
    step (skew A) false f x = avg f - act (skew A) f x := by
  simp only [step, act, Bool.false_eq_true, ite_false, add_mul, one_mul, spe_avg_add]
  rw [sub_eq_add_neg, ← spe_avg_neg]
  congr 1
  exact spe_avg_congr fun y => by rw [skew_swap A y x, neg_mul]

end Arbor
end
end
end

section
section
noncomputable section
namespace Arbor

universe v

def Shape.bareSign : Shape → Signed
  | .node n c => .node n (fun i => decide (Even i.val)) (fun i => (c i).bareSign)

@[simp] theorem Shape.bareSign_shape (t : Shape) : t.bareSign.shape = t := by
  induction t with
  | node n c ih =>
    rw [Shape.bareSign, Signed.shape, show (fun i => (c i).bareSign.shape) = c from funext ih]

private theorem bare_prod (F : Bool → ℝ) (h : ∀ d, 0 ≤ F d)
    (hp : F true * F false ≤ 1) (n : ℕ) :
    (∏ i : Fin n, F (decide (Even i.val))) ≤ if Even n then 1 else F true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    apply (mul_le_mul_of_nonneg_right ih (h _)).trans
    by_cases he : Even n
    · simp [Nat.even_add_one, he]
    · simpa [Nat.even_add_one, he] using hp

variable {W : Type*} [Fintype W] [Nonempty W]

omit [Nonempty W] in
private theorem bare_single (A : W → W → Prop) (d : Bool) (x : W)
    (f : W → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    0 ≤ step (skew A) d f x ∧ step (skew A) d f x ≤ step (skew A) d (fun _ => 1) x := by
  have hh : ∀ y, 0 ≤ 1 + if d then skew A x y else skew A y x := by
    intro y
    split
    · linarith only [(abs_le.mp (skew_abs_le A x y)).1]
    · linarith only [(abs_le.mp (skew_abs_le A y x)).1]
  exact ⟨spe_avg_nn (fun y => mul_nonneg (hh y) (hf y).1),
    spe_avg_mono (fun y => mul_le_mul_of_nonneg_left (hf y).2 (hh y))⟩

private theorem bare_node_msg {n : ℕ} {c : Fin n → Shape}
    (A : W → W → Prop) (x : W)
    (h : ∀ i y, 0 ≤ msg (skew A) (c i).bareSign y ∧ msg (skew A) (c i).bareSign y ≤ 1) :
    0 ≤ msg (skew A) (Shape.node n c).bareSign x ∧
    msg (skew A) (Shape.node n c).bareSign x ≤
      if Even n then 1 else step (skew A) true (fun _ => 1) x := by
  rw [Shape.bareSign, msg]
  have he (i : Fin n) := bare_single A (decide (Even i.val)) x _ (h i)
  refine ⟨Finset.prod_nonneg (fun i _ => (he i).1), ?_⟩
  apply (Finset.prod_le_prod₀ (fun i _ => (he i).1) (fun i _ => (he i).2)).trans
  apply bare_prod (fun d => step (skew A) d (fun _ => 1) x)
  · exact fun d => (bare_single A d x _ (fun _ => ⟨zero_le_one,le_rfl⟩)).1
  · rw [step_true, step_false_skew, spe_avg_const]
    nlinarith only [sq_nonneg (act (skew A) (fun _ => 1) x)]

theorem bareSign_bound (t : Shape) (ht : t.Bare) (A : W → W → Prop) (x : W) :
    0 ≤ msg (skew A) t.bareSign x ∧ msg (skew A) t.bareSign x ≤ 1 := by
  induction t generalizing x with
  | node n c ih =>
    obtain ⟨he,hc⟩ := Shape.bare_node.mp ht
    simpa only [ite_eq_left he] using
      (bare_node_msg (c:=c) A x (fun i y => ih i (hc i) y))

private theorem bare_single_avg (A : W → W → Prop) :
    avg (step (skew A) true (fun _ => 1)) = 1 := by
  have h := dot_act_self_zero A (fun _ => 1)
  simp only [dot, one_mul] at h
  have hh : step (skew A) true (fun _ => 1) =
      fun x => 1 + act (skew A) (fun _ => 1) x := by
    funext x
    rw [step_true,spe_avg_const]
  rw [hh, spe_avg_add, h, spe_avg_const, add_zero]

theorem bare_children_good {n : ℕ} {c : Fin n → Shape} (h : ∀ i, (c i).Bare) :
    ∃ s : Signed, s.shape = .node n c ∧ Good.{v} s := by
  refine ⟨(Shape.node n c).bareSign, Shape.bareSign_shape _, ?_⟩
  intro W _ _ _ A _ _
  have hbd := fun x => (bare_node_msg (c:=c) A x (fun i => bareSign_bound _ (h i) A)).2
  by_cases he : Even n
  · apply le_trans _ (spe_avg_const (W:=W) 1).le
    exact spe_avg_mono fun x => by simpa only [ite_eq_left he] using hbd x
  · apply le_trans _ (bare_single_avg A).le
    exact spe_avg_mono fun x => by simpa only [ite_eq_right he] using hbd x

end Arbor
end
end

section
noncomputable section
namespace Arbor

private theorem triple_pair_bound {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    -(a*b) - a*c - b*c ≤ 1 := by
  have h₁ := mul_nonneg
    (mul_nonneg (show 0 ≤ 1+a by linarith only [(abs_le.mp ha).1])
      (show 0 ≤ 1+b by linarith only [(abs_le.mp hb).1]))
    (show 0 ≤ 1+c by linarith only [(abs_le.mp hc).1])
  have h₂ := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (abs_le.mp ha).2) (sub_nonneg.mpr (abs_le.mp hb).2))
    (sub_nonneg.mpr (abs_le.mp hc).2)
  linarith only [h₁, h₂]

variable {W : Type*}

private def cyc (K : W → W → ℝ) (x y z w : W) : ℝ :=
  (K y x * K y z) * (K w x * K w z)

private theorem cyc_three (A : W → W → Prop) (x y z w : W) :
    cyc (skew A) x y z w + cyc (skew A) y x z w + cyc (skew A) x z y w ≤ 1 := by
  have hprod (a b c d : W) : |skew A a b * skew A c d| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (skew_abs_le A c d)).trans (skew_abs_le A a b)
  refine le_trans ?_ (triple_pair_bound (hprod x y z w)
    (show |-(skew A x z * skew A y w)| ≤ 1 by rw [abs_neg]; exact hprod x z y w)
    (hprod x w y z))
  unfold cyc
  rw [skew_swap A y x, skew_swap A w x, skew_swap A w z, skew_swap A w y,
    skew_swap A z x, skew_swap A z y]
  exact le_of_eq (by ring)

variable [Fintype W]

def gram (K : W → W → ℝ) (p : W × W) : ℝ :=
  avg fun z => K z p.1 * K z p.2

private def quadAvg (F : W → W → W → W → ℝ) : ℝ :=
  avg fun x => avg fun y => avg fun z => avg (F x y z)

private theorem quadSwap₁ (F : W → W → W → W → ℝ) :
    quadAvg (fun x y z w => F y x z w) = quadAvg F :=
  spe_avg_swap (fun x y => avg fun z => avg (F y x z))

private theorem quadSwap₂ (F : W → W → W → W → ℝ) :
    quadAvg (fun x y z w => F x z y w) = quadAvg F :=
  spe_avg_congr fun x => spe_avg_swap (fun y z => avg (F x z y))

theorem spe_avg_mul_pair (f g : W → ℝ) :
    avg (fun x => avg (fun y => f x * g y)) = avg f * avg g := by
  simp only [spe_avg_smul, spe_avg_mul]

private theorem quad_gram (K : W → W → ℝ) :
    quadAvg (cyc K) = dot (gram K) (gram K) := by
  rw [← quadSwap₂, dot, spe_avg_prod]
  apply spe_avg_congr
  intro x
  apply spe_avg_congr
  intro z
  exact spe_avg_mul_pair (fun y => K y x * K y z) (fun w => K w x * K w z)

theorem gram_skew_bound [Nonempty W] (A : W → W → Prop) :
    dot (gram (skew A)) (gram (skew A)) ≤ 1/3 := by
  let F := cyc (skew A)
  let G := fun x y z w => F y x z w
  let H := fun x y z w => F x z y w
  have h : quadAvg (fun x y z w => F x y z w + G x y z w + H x y z w) ≤ 1 := by
    unfold quadAvg
    rw [← spe_avg_const (W := W) 1]
    apply spe_avg_mono
    intro x
    rw [← spe_avg_const (W := W) 1]
    apply spe_avg_mono
    intro y
    rw [← spe_avg_const (W := W) 1]
    apply spe_avg_mono
    intro z
    rw [← spe_avg_const (W := W) 1]
    exact spe_avg_mono (fun w => cyc_three A x y z w)
  have add : quadAvg (fun x y z w => F x y z w + G x y z w + H x y z w) =
      quadAvg F + quadAvg G + quadAvg H := by simp only [quadAvg, spe_avg_add]
  rw [add, show quadAvg G = quadAvg F from quadSwap₁ F,
    show quadAvg H = quadAvg F from quadSwap₂ F] at h
  change quadAvg (cyc (skew A)) + quadAvg (cyc (skew A)) + quadAvg (cyc (skew A)) ≤ 1 at h
  rw [quad_gram] at h
  linarith only [h]

omit [Fintype W] in
private theorem skew_triangle (A : W → W → Prop) (x y z : W) :
    skew A x y * skew A x z + skew A y x * skew A y z + skew A z x * skew A z y ≤ 1 := by
  refine le_trans ?_ (triple_pair_bound (skew_abs_le A x y)
    (skew_abs_le A y z) (skew_abs_le A z x))
  rw [skew_swap A x z, skew_swap A y x, skew_swap A z y]
  exact le_of_eq (by ring)

private def triAvg (F : W → W → W → ℝ) : ℝ :=
  avg fun x => avg fun y => avg (F x y)

private theorem triSwap₁ (F : W → W → W → ℝ) :
    triAvg (fun x y z => F y x z) = triAvg F :=
  spe_avg_swap (fun x y => avg (F y x))

private theorem triSwap₃ (F : W → W → W → ℝ) :
    triAvg (fun x y z => F z x y) = triAvg F := by
  unfold triAvg
  rw [spe_avg_swap (fun x z => avg (F x z))]
  exact spe_avg_congr fun x => spe_avg_swap (fun y z => F z x y)

theorem skew_bias_sq_le [Nonempty W] (A : W → W → Prop) :
    avg (fun x => (act (skew A) (fun _ => 1) x)^2) ≤ 1/3 := by
  let F := fun x y z => skew A x y * skew A x z
  let G := fun x y z => F y x z
  let H := fun x y z => F z x y
  have h : triAvg (fun x y z => F x y z + G x y z + H x y z) ≤ 1 := by
    unfold triAvg
    rw [← spe_avg_const (W := W) 1]
    apply spe_avg_mono
    intro x
    rw [← spe_avg_const (W := W) 1]
    apply spe_avg_mono
    intro y
    rw [← spe_avg_const (W := W) 1]
    exact spe_avg_mono (skew_triangle A x y)
  have add : triAvg (fun x y z => F x y z + G x y z + H x y z) =
      triAvg F + triAvg G + triAvg H := by simp only [triAvg, spe_avg_add]
  rw [add, show triAvg G = triAvg F from triSwap₁ F,
    show triAvg H = triAvg F from triSwap₃ F] at h
  have eq : triAvg F = avg (fun x => (act (skew A) (fun _ => 1) x)^2) := by
    apply spe_avg_congr
    intro x
    simp only [act, mul_one, sq]
    exact spe_avg_mul_pair (skew A x) (skew A x)
  rw [eq] at h
  linarith only [h]

end Arbor
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W]

private def rkOne (f : W → ℝ) (p : W × W) : ℝ :=
  f p.1 * f p.2

private theorem rkOne_dot (f g : W → ℝ) :
    dot (rkOne f) (rkOne g) = (dot f g)^2 := by
  rw [dot, spe_avg_prod, sq, dot, ← spe_avg_mul_pair]
  apply spe_avg_congr
  intro x
  apply spe_avg_congr
  intro y
  simp only [rkOne]
  ring

private theorem gram_dot (K : W → W → ℝ) (f : W → ℝ) :
    dot (gram K) (rkOne f) = dot (act K f) (act K f) := by
  unfold dot gram
  simp only [← spe_avg_mul]
  rw [spe_avg_swap (fun p : W × W => fun z => K z p.1 * K z p.2 * rkOne f p)]
  apply spe_avg_congr
  intro z
  rw [spe_avg_prod, act, ← spe_avg_mul_pair]
  apply spe_avg_congr
  intro x
  apply spe_avg_congr
  intro y
  simp only [rkOne]
  ring

private theorem pair_energy {f g : W → ℝ} (ho : dot f g = 0) (s t : ℝ) :
    let P := fun p => s * rkOne f p + t * rkOne g p
    dot P P = s^2 * (dot f f)^2 + t^2 * (dot g g)^2 := by
  dsimp only
  simp only [dot_add, dot_add_right, dot_smul, dot_smul_right, rkOne_dot,
    dot_comm g f, ho]
  ring

private theorem energy_step (A : W → W → Prop) (f : W → ℝ) :
    (dot (act (skew A) f) (act (skew A) f))^2 ≤
      dot f f * dot (act (skew A) (act (skew A) f)) (act (skew A) (act (skew A) f)) := by
  rw [dot_act_skew, neg_sq]
  exact dot_cauchy _ _

private theorem double_bound (a b c D : ℝ) (hD0 : 0 ≤ D) (h : b^2 ≤ a*c)
    (hv : (b*b+a*c)^2 ≤ D*(b^2*a^2+a^2*b^2)) :
    2*b^2 ≤ D*a^2 := by
  by_cases hb : b = 0
  · have hD : 0 ≤ D*a^2 := by
      positivity
    simpa [hb] using hD
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hb)).mp
  have h' : (2*b^2)^2 ≤ (b*b+a*c)^2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith only [h]) _
  nlinarith only [h',hv]

theorem act_skew_quartic (A : W → W → Prop) (f : W → ℝ) :
    2 * (dot (act (skew A) f) (act (skew A) f))^2 ≤
      dot (gram (skew A)) (gram (skew A)) * (dot f f)^2 := by
  let g := act (skew A) f
  let a := dot f f
  let b := dot g g
  let P := fun p => b * rkOne f p + a * rkOne g p
  have hn : dot P P = b^2*a^2 + a^2*b^2 :=
    pair_energy (dot_act_self_zero A f) b a
  have hv := dot_cauchy (gram (skew A)) P
  rw [hn] at hv
  have hq : dot (gram (skew A)) P = b*b + a*dot (act (skew A) g) (act (skew A) g) := by
    unfold P
    rw [dot_add_right, dot_smul_right, dot_smul_right, gram_dot, gram_dot]
  rw [hq] at hv
  exact double_bound _ _ _ _ (dot_nn _) (energy_step A f) hv

theorem act_skew_six [Nonempty W] (A : W → W → Prop) (f : W → ℝ) :
    6 * (dot (act (skew A) f) (act (skew A) f))^2 ≤ (dot f f)^2 := by
  have he := (act_skew_quartic A f).trans
    (mul_le_mul_of_nonneg_right (gram_skew_bound A) (sq_nonneg _))
  linarith only [he]

theorem act_skew_dot_le [Nonempty W] (A : W → W → Prop) (f : W → ℝ) :
    dot (act (skew A) f) (act (skew A) f) ≤ 49 / 120 * dot f f := by
  have he := act_skew_six A f
  have hm := dot_nn f
  have hp : 0 ≤ 49 / 120 * dot f f := by positivity
  by_contra! h
  have h' := pow_lt_pow_left₀ h hp (by decide : (2:ℕ) ≠ 0)
  nlinarith only [he,h',sq_nonneg (dot f f)]

theorem act_skew_sq_le [Nonempty W] (A : W → W → Prop) (f : W → ℝ) :
    avg (fun x => (act (skew A) f x)^2) ≤ (49 / 120 : ℝ) * avg (fun x => (f x)^2) := by
  simpa only [dot_self] using act_skew_dot_le A f

end Arbor
end
end

section
noncomputable section
namespace Arbor

variable {W : Type*} [Fintype W]

def runPath (K : W → W → ℝ) (n : ℕ) : W → ℝ :=
  (step K true)^[n] (fun _ => 1)

theorem runPath_zero (K : W → W → ℝ) : runPath K 0 = fun _ => 1 := rfl

theorem runPath_succ (K : W → W → ℝ) (n : ℕ) :
    runPath K (n+1) = step K true (runPath K n) := by
  rw [runPath, runPath, Function.iterate_succ_apply']

omit [Fintype W] in
theorem run_weight (A : W → W → Prop) (d : Bool) (x y : W) :
    0 ≤ (1 + if d then skew A x y else skew A y x) ∧
    (1 + if d then skew A x y else skew A y x) ≤ 2 := by
  have h (a b : W) := abs_le.mp (skew_abs_le A a b)
  split
  · constructor <;> linarith only [h x y]
  · constructor <;> linarith only [h y x]

theorem run_step_mono (A : W → W → Prop) (d : Bool) {f g : W → ℝ}
    (h : ∀ x, f x ≤ g x) (x : W) : step (skew A) d f x ≤ step (skew A) d g x :=
  spe_avg_mono (fun y => mul_le_mul_of_nonneg_left (h y) (run_weight A d x y).1)

theorem run_step_nonneg (A : W → W → Prop) (d : Bool) {f : W → ℝ}
    (h : ∀ x, 0 ≤ f x) (x : W) : 0 ≤ step (skew A) d f x :=
  spe_avg_nn (fun y => mul_nonneg (run_weight A d x y).1 (h y))

theorem run_step_le_twice (A : W → W → Prop) (d : Bool) {f : W → ℝ}
    (h : ∀ x, 0 ≤ f x) (x : W) : step (skew A) d f x ≤ 2 * avg f := by
  rw [← spe_avg_smul]
  exact spe_avg_mono (fun y => mul_le_mul_of_nonneg_right (run_weight A d x y).2 (h y))

theorem runPath_nonneg (A : W → W → Prop) (n : ℕ) :
    ∀ x, 0 ≤ runPath (skew A) n x := by
  induction n with
  | zero => exact fun _ => zero_le_one
  | succ n ih =>
    rw [runPath_succ]
    exact run_step_nonneg A true ih

def runGeom (K : W → W → ℝ) : ℕ → (W → ℝ) → W → ℝ
  | 0, f => f
  | n+1, f => fun x => f x + act K (runGeom K n f) x

theorem runGeom_comm (K : W → W → ℝ) (n : ℕ) (f : W → ℝ) :
    act K (runGeom K n f) = runGeom K n (act K f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [runGeom, runGeom, act_add, ih]

theorem runGeom_pair (A : W → W → Prop) (n : ℕ) (f : W → ℝ) :
    dot f (runGeom (skew A) (n+2) f) =
      dot f f - dot (act (skew A) f) (runGeom (skew A) n (act (skew A) f)) := by
  rw [runGeom, dot_add_right, ← neg_neg (dot f (act (skew A) (runGeom (skew A) (n+1) f))),
    ← dot_act_skew, runGeom, dot_add_right, runGeom_comm,
    dot_comm (act (skew A) f) f, dot_act_self_zero, zero_add, sub_eq_add_neg]

variable [Nonempty W]

theorem runGeom_bounds (A : W → W → Prop) (n : ℕ) (f : W → ℝ) :
    71 / 120 * dot f f ≤ dot f (runGeom (skew A) n f) ∧
    dot f (runGeom (skew A) n f) ≤ dot f f := by
  induction n using Nat.twoStepInduction generalizing f with
  | zero =>
    rw [runGeom]
    exact ⟨by linarith only [dot_nn f], le_rfl⟩
  | one =>
    rw [runGeom,runGeom,dot_add_right,dot_act_self_zero,add_zero]
    exact ⟨by linarith only [dot_nn f], le_rfl⟩
  | more n ih _ =>
    rw [runGeom_pair]
    obtain ⟨h₁,h₂⟩ := ih (act (skew A) f)
    exact ⟨by linarith only [h₂,act_skew_dot_le A f],
      by linarith only [h₁,dot_nn (act (skew A) f)]⟩

omit [Nonempty W] in
private theorem run_avg_one (f : W → ℝ) : dot (fun _ => 1) f = avg f := by
  simp only [dot, one_mul]

theorem runGeom_avg_le (A : W → W → Prop) (n : ℕ) :
    avg (runGeom (skew A) n (fun _ => 1)) ≤ 1 := by
  have h := (runGeom_bounds A n (fun _ => 1)).2
  rwa [run_avg_one,run_avg_one,spe_avg_const] at h

theorem runPath_le_geom (A : W → W → Prop) (n : ℕ) :
    ∀ x, runPath (skew A) n x ≤ runGeom (skew A) n (fun _ => 1) x := by
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    intro x
    rw [runPath_succ]
    apply (run_step_mono A true ih x).trans
    rw [step_true, runGeom]
    exact add_le_add_left (runGeom_avg_le A n) _

theorem runPath_avg_le (A : W → W → Prop) (n : ℕ) :
    avg (runPath (skew A) n) ≤ 1 :=
  (spe_avg_mono (runPath_le_geom A n)).trans (runGeom_avg_le A n)

theorem runPath_avg_saving (A : W → W → Prop) (n : ℕ) :
    avg (runPath (skew A) (n+2)) ≤
      1 - (71 / 120) * dot (act (skew A) (fun _ => 1)) (act (skew A) (fun _ => 1)) := by
  apply (spe_avg_mono (runPath_le_geom A (n+2))).trans
  rw [← run_avg_one, runGeom_pair, run_avg_one (W:=W) (fun _ => 1), spe_avg_const]
  exact sub_le_sub_left (runGeom_bounds A n (act (skew A) (fun _ => 1))).1 _

theorem runPath_step_bound (A : W → W → Prop) (d : Bool) (n : ℕ) (x : W) :
    0 ≤ step (skew A) d (runPath (skew A) n) x ∧
    step (skew A) d (runPath (skew A) n) x ≤ 2 := by
  have h := runPath_nonneg A n
  exact ⟨run_step_nonneg A d h x, (run_step_le_twice A d h x).trans
    (mul_le_of_le_one_right (by norm_num) (runPath_avg_le A n))⟩

end Arbor
end
end

section
noncomputable section
namespace Arbor
open Finset

universe v

inductive Shape.BarePath : Shape → Prop
  | stop {t : Shape} (ht : t.Bare) : Shape.BarePath t
  | branch {n : ℕ} {c : Fin n → Shape} (j : Fin n) (h : Odd n)
      (hp : Shape.BarePath (c j)) (hs : ∀ i, i ≠ j → (c i).Bare) :
      Shape.BarePath (.node n c)

def PathBound (s : Signed) (n : ℕ) : Prop :=
  ∀ (W : Type v) [Fintype W] [Nonempty W] (A : W → W → Prop) (x : W),
    0 ≤ msg (skew A) s x ∧ msg (skew A) s x ≤ runPath (skew A) n x

theorem bare_balance {n : ℕ} (S : Finset (Fin n)) :
    ∃ d : Fin n → Bool, ∀ F : Bool → ℝ, (∀ s, 0 ≤ F s) → F true * F false ≤ 1 →
      (∏ i ∈ S, F (d i)) ≤ if Even S.card then 1 else F false := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => true, fun F _ _ => by simp⟩
  | @insert i S hi ih =>
    obtain ⟨d,hd⟩ := ih
    let s := if Even S.card then false else true
    let d' := fun j => if j = i then s else d j
    refine ⟨d',?_⟩
    intro F hF hm
    have he : (∏ j ∈ S, F (d' j)) = ∏ j ∈ S, F (d j) := by
      refine prod_congr rfl fun j hj => ?_
      have hn : j ≠ i := fun h => hi (h ▸ hj)
      simp [d',hn]
    rw [prod_insert hi, he, show d' i = s by simp [d'], card_insert_of_notMem hi]
    apply (mul_le_mul_of_nonneg_left (hd F hF hm) (hF s)).trans
    by_cases h : Even S.card
    · simp [s,h,Nat.even_add_one]
    · simpa [s,h,Nat.even_add_one] using hm

private theorem bare_path_attach {n l : ℕ} {c : Fin n → Shape}
    (j : Fin n) (hs : ∀ i, i ≠ j → (c i).Bare)
    {t : Signed} (he : t.shape = c j) (ht : PathBound.{v} t l) :
    ∃ u : Signed, u.shape = .node n c ∧
      ∀ (W : Type v) [Fintype W] [Nonempty W] (A : W → W → Prop) (x : W),
      0 ≤ msg (skew A) u x ∧ msg (skew A) u x ≤
        runPath (skew A) (l+1) x *
          (if Even (n-1) then 1 else step (skew A) false (fun _ => 1) x) := by
  let S := (univ : Finset (Fin n)).erase j
  obtain ⟨d,hd⟩ := bare_balance S
  let dir := fun i => if i = j then true else d i
  let child := fun i => if i = j then t else (c i).bareSign
  refine ⟨.node n dir child, ?_, ?_⟩
  · rw [Signed.shape]
    refine congrArg (Shape.node n) (funext fun i => ?_)
    by_cases hi : i = j
    · simp [child,hi,he]
    · simp [child,hi]
  intro W _ _ A x
  let F := fun s => step (skew A) s (fun _ => 1) x
  let f := fun i => step (skew A) (dir i) (msg (skew A) (child i)) x
  have hfn (i : Fin n) : 0 ≤ f i := by
    apply run_step_nonneg A (dir i) _ x
    intro y
    by_cases hi : i = j
    · simpa only [child,ite_eq_left hi] using (ht W A y).1
    · simpa only [child,ite_eq_right hi] using (bareSign_bound _ (hs i hi) A y).1
  have hF (s : Bool) : 0 ≤ F s :=
    run_step_nonneg A s (fun _ => zero_le_one) x
  have hm : F true * F false ≤ 1 := by
    unfold F
    rw [step_true,step_false_skew,spe_avg_const]
    nlinarith only [sq_nonneg (act (skew A) (fun _ => 1) x)]
  have hside : (∏ i ∈ S, f i) ≤ if Even (n-1) then 1 else F false := by
    have hb := hd F hF hm
    rw [show S.card = n-1 by simp [S]] at hb
    apply le_trans _ hb
    refine prod_le_prod₀ (fun i _ => hfn i) (fun i hi => ?_)
    have hn : i ≠ j := (mem_erase.mp hi).1
    simp only [f,dir,child,F,ite_eq_right hn]
    exact run_step_mono A (d i) (fun y => (bareSign_bound _ (hs i hn) A y).2) x
  have hmain : f j ≤ runPath (skew A) (l+1) x := by
    simp only [f,dir,child,ite_true,runPath_succ]
    exact run_step_mono A true (fun y => (ht W A y).2) x
  rw [msg]
  change 0 ≤ ∏ i, f i ∧ (∏ i, f i) ≤ _
  refine ⟨prod_nonneg (fun i _ => hfn i),?_⟩
  rw [← mul_prod_erase _ f (mem_univ j)]
  exact mul_le_mul hmain hside (prod_nonneg (fun i _ => hfn i)) (runPath_nonneg A _ x)

theorem barePath_bound {t : Shape} (h : t.BarePath) :
    ∃ (s : Signed) (l : ℕ), s.shape = t ∧ PathBound.{v} s l := by
  induction h with
  | @stop t ht =>
    exact ⟨t.bareSign,0,Shape.bareSign_shape t,fun _ _ _ A x => bareSign_bound t ht A x⟩
  | @branch n c j ho _ hs ih =>
    obtain ⟨s,l,he,ht⟩ := ih
    obtain ⟨u,hu,hg⟩ := bare_path_attach j hs he ht
    refine ⟨u,l+1,hu,?_⟩
    intro W _ _ A x
    have hpar : Even (n-1) := by
      obtain ⟨k,rfl⟩ := ho
      exact ⟨k, by omega⟩
    simpa only [ite_eq_left hpar, mul_one] using hg W A x

theorem run_reverse_avg {W : Type*} [Fintype W] [Nonempty W] (A : W → W → Prop)
    (f : W → ℝ) :
    avg (fun x => f x * step (skew A) false (fun _ => 1) x) =
      avg (step (skew A) true f) := by
  have h := dot_act_skew A f (fun _ => 1)
  simp only [dot,mul_one] at h
  have he : step (skew A) true f = fun x => avg f + act (skew A) f x :=
    funext (step_true _ _)
  simp only [he,step_false_skew,spe_avg_const,mul_sub,mul_one,spe_avg_sub,spe_avg_add,
    h]
  rw [sub_eq_add_neg]

theorem bare_path_child_good {n : ℕ} {c : Fin n → Shape}
    (j : Fin n) (hp : (c j).BarePath) (hs : ∀ i, i ≠ j → (c i).Bare) :
    ∃ s : Signed, s.shape = .node n c ∧ Good.{v} s := by
  obtain ⟨s,l,he,ht⟩ := barePath_bound.{v} hp
  obtain ⟨u,hu,hg⟩ := bare_path_attach j hs he ht
  refine ⟨u, hu, ?_⟩
  intro W _ _ _ A _ _
  apply (spe_avg_mono (fun x => (hg W A x).2)).trans
  by_cases h : Even (n-1)
  · simpa only [ite_eq_left h,mul_one] using runPath_avg_le A (l+1)
  simp only [ite_eq_right h]
  rw [run_reverse_avg, ← runPath_succ]
  exact runPath_avg_le A _

end Arbor
end
end

section
noncomputable section
namespace Arbor

def bandSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem bandSign_true : bandSign true = 1 := rfl
@[simp] theorem bandSign_false : bandSign false = -1 := rfl

@[simp] theorem bandSign_not (b : Bool) : bandSign (!b) = -bandSign b := by
  cases b <;> simp

@[simp] theorem abs_bandSign (b : Bool) : |bandSign b| = 1 := by
  cases b <;> simp

theorem bandSign_mul (b c : Bool) : bandSign (b == c) = bandSign b * bandSign c := by
  cases b <;> cases c <;> simp

end Arbor
end
end

section
noncomputable section
open scoped Classical
open Finset

namespace Arbor.GrandOrderData

structure Pairs (ι : Type*) where
  k : ℕ
  lo : Fin k → ι
  hi : Fin k → ι
  last : Option ι

variable {ι : Type*}

def noneLeft (ι : Type*) : Pairs ι := ⟨0, Fin.elim0, Fin.elim0, none⟩

def oneLeft (x : ι) : Pairs ι := ⟨0, Fin.elim0, Fin.elim0, some x⟩

def push (x y : ι) (p : Pairs ι) : Pairs ι :=
  ⟨p.k+1, Fin.cons x p.lo, Fin.cons y p.hi, p.last⟩

inductive Sorted (B : ι → ℝ) : Finset ι → Pairs ι → Prop
  | nil : Sorted B ∅ (noneLeft ι)
  | one (x : ι) : Sorted B {x} (oneLeft x)
  | step {s : Finset ι} {p : Pairs ι} {x y : ι}
      (hx : x ∉ insert y s) (hy : y ∉ s) (hxy : B x ≤ B y)
      (hmin : ∀ z ∈ s, B y ≤ B z) (tail : Sorted B s p) :
      Sorted B (insert x (insert y s)) (push x y p)

variable {B : ι → ℝ} {s : Finset ι} {p : Pairs ι}

lemma make (B : ι → ℝ) (m : ℕ) (s : Finset ι) (hm : s.card ≤ m) :
    ∃ p, Sorted B s p := by
  induction m generalizing s with
  | zero =>
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)]
    exact ⟨_,Sorted.nil⟩
  | succ m ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,hmin⟩ := exists_min_image s B hs
      by_cases h : (s.erase x).Nonempty
      · obtain ⟨y,hy,hmin'⟩ := exists_min_image _ B h
        have hlt := card_le_card (erase_subset y (s.erase x))
        rw [card_erase_of_mem hx] at hlt
        obtain ⟨p,hp⟩ := ih ((s.erase x).erase y) (by omega)
        have hx' : x ∉ insert y ((s.erase x).erase y) := by simp [insert_erase hy]
        have htail := Sorted.step hx' (notMem_erase y (s.erase x))
          (hmin y (mem_erase.mp hy).2)
          (fun z hz => hmin' z (mem_erase.mp hz).2) hp
        rw [insert_erase hy, insert_erase hx] at htail
        exact ⟨_,htail⟩
      · have he := insert_erase hx
        rw [not_nonempty_iff_eq_empty.mp h, insert_empty_eq] at he
        rw [← he]
        exact ⟨_,Sorted.one x⟩
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨_,Sorted.nil⟩

namespace Sorted

lemma members (h : Sorted B s p) :
    (∀ i, p.lo i ∈ s ∧ p.hi i ∈ s ∧ B (p.lo i) ≤ B (p.hi i)) ∧
    ∀ z, p.last = some z → z ∈ s := by
  induction h with
  | nil => exact ⟨fun i => Fin.elim0 i, by simp [noneLeft]⟩
  | one x => exact ⟨fun i => Fin.elim0 i, by simp [oneLeft]⟩
  | @step t q x y hx hy hxy hmin hp ih =>
    constructor
    · intro i
      change Fin (q.k+1) at i
      cases i using Fin.cases with
      | zero => simp [push,hxy]
      | succ j =>
        obtain ⟨hl,hh,hle⟩ := ih.1 j
        simp [push,hl,hh,hle]
    · intro z he
      exact mem_insert_of_mem (mem_insert_of_mem (ih.2 z he))

lemma ordered (h : Sorted B s p) :
    ∀ i j, i < j → B (p.hi i) ≤ B (p.lo j) := by
  induction h with
  | nil => exact fun i => Fin.elim0 i
  | one x => exact fun i => Fin.elim0 i
  | @step t q x y hx hy hxy hmin hp ih =>
    intro i j hij
    change Fin (q.k+1) at i j
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero i hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => simpa only [push, Fin.cons_zero, Fin.cons_succ] using hmin _ (hp.members.1 j).1
      | succ i =>
        simpa only [push, Fin.cons_succ] using ih i j (Fin.succ_lt_succ_iff.mp hij)

lemma largest (h : Sorted B s p) : ∀ z, p.last = some z → ∀ x ∈ s, B x ≤ B z := by
  induction h with
  | nil => simp [noneLeft]
  | one x => simp [oneLeft]
  | @step t q x y hx hy hxy hmin hp ih =>
    intro z hz a ha
    have hyz := hmin z (hp.members.2 z hz)
    rcases mem_insert.mp ha with rfl|ha
    · exact hxy.trans hyz
    rcases mem_insert.mp ha with rfl|ha
    · exact hyz
    exact ih z hz a ha

lemma zip_sum_push {E : Type*} [AddCommMonoid E] (x y : ι) (q : Pairs ι) (f : ι → ι → E) :
    (∑ i, f ((push x y q).hi i) ((push x y q).lo i)) =
      f y x + ∑ i, f (q.hi i) (q.lo i) := by
  change (∑ i : Fin (q.k+1), f (Fin.cons (α := fun _ => ι) y q.hi i) (Fin.cons (α := fun _ => ι) x q.lo i)) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma total {E : Type*} [AddCommMonoid E] (h : Sorted B s p) (w : ι → E) :
    ∑ i ∈ s, w i = (∑ i, (w (p.hi i) + w (p.lo i))) + p.last.elim 0 w := by
  induction h with
  | nil =>
    change (∑ i ∈ (∅ : Finset ι), w i) = (∑ i : Fin 0, (w i.elim0 + w i.elim0)) + 0
    simp
  | one x =>
    change (∑ i ∈ ({x} : Finset ι), w i) = (∑ i : Fin 0, (w i.elim0 + w i.elim0)) + w x
    simp
  | @step t q x y hx hy hxy hmin hp ih =>
    rw [sum_insert hx, sum_insert hy, ih]
    rw [zip_sum_push x y q (fun a b => w a + w b)]
    change _ = _ + q.last.elim 0 w
    ac_rfl

lemma gaps (h : Sorted B s p) (a : ℝ) (ha : a ≤ 1) (hb : ∀ x ∈ s, a ≤ B x ∧ B x ≤ 1) :
    (∑ i, (B (p.hi i) - B (p.lo i))) ≤ p.last.elim 1 B - a := by
  induction h generalizing a with
  | nil => simpa [noneLeft] using ha
  | one x => simpa [oneLeft] using (hb x (mem_singleton_self x)).1
  | @step t q x y hx hy hxy hmin hp ih =>
    have hx₀ := (hb x (mem_insert_self _ _)).1
    have hy₁ := (hb y (mem_insert_of_mem (mem_insert_self _ _))).2
    have h' := ih (B y) hy₁ (fun z hz => ⟨hmin z hz,
      (hb z (mem_insert_of_mem (mem_insert_of_mem hz))).2⟩)
    rw [zip_sum_push x y q (fun a b => B a - B b)]
    change _ ≤ q.last.elim 1 B - a
    linarith only [hx₀,h']

lemma signs (h : Sorted B s p) :
    ∀ (ε : Fin p.k → Bool) (z : Bool), ∃ u : ι → Bool,
      (∀ i, u (p.hi i) = ε i ∧ u (p.lo i) = !(ε i)) ∧
        ∀ x, p.last = some x → u x = z := by
  induction h with
  | nil =>
    intro ε z
    exact ⟨fun _ => z,fun i => Fin.elim0 i,fun _ _ => rfl⟩
  | one x =>
    intro ε z
    exact ⟨fun _ => z,fun i => Fin.elim0 i,fun _ _ => rfl⟩
  | @step t q x y hx hy hxy hmin hp ih =>
    intro ε z
    change Fin (q.k+1) → Bool at ε
    obtain ⟨v,hv,hz⟩ := ih (fun i => ε i.succ) z
    let u (w : ι) : Bool := if w = x then !(ε 0) else if w = y then ε 0 else v w
    have hu (w : ι) (hw : w ∈ t) : u w = v w := by
      have h₁ : w ≠ x := fun e => hx (mem_insert_of_mem (e ▸ hw))
      have h₂ : w ≠ y := fun e => hy (e ▸ hw)
      simp [u,h₁,h₂]
    refine ⟨u,?_,?_⟩
    · intro i
      change Fin (q.k+1) at i
      cases i using Fin.cases with
      | zero =>
        have hyx : y ≠ x := fun e => hx (e ▸ mem_insert_self y t)
        simp [push,u,hyx]
      | succ i =>
        simp only [push, Fin.cons_succ, hu _ (hp.members.1 i).1, hu _ (hp.members.1 i).2.1]
        exact hv i
    · intro w hw
      exact (hu w (hp.members.2 w hw)).trans (hz w hw)

end Sorted
end Arbor.GrandOrderData
end
end
end

section
section
noncomputable section
open scoped Classical
open Finset
namespace Arbor

structure GrandOrder {ι : Type*} [Fintype ι] (B : ι → ℝ) extends GrandOrderData.Pairs ι where
  hB : ∀ i, 0 ≤ B i ∧ B i ≤ 1
  sorted : GrandOrderData.Sorted B univ toPairs

namespace GrandOrder

variable {ι : Type*} [Fintype ι] {B : ι → ℝ}

theorem exists_order (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i ∧ B i ≤ 1) :
    Nonempty (GrandOrder B) := by
  obtain ⟨p,h⟩ := GrandOrderData.make B univ.card univ le_rfl
  exact ⟨⟨p,hB,h⟩⟩

variable (p : GrandOrder B)

def rep {E : Type*} [Zero E] (w : ι → E) : E := p.last.elim 0 w

def diff {E : Type*} [Sub E] (w : ι → E) (i : Fin p.k) : E :=
  w (p.hi i) - w (p.lo i)

def gap : Fin p.k → ℝ := p.diff B

lemma total {E : Type*} [AddCommMonoid E] (w : ι → E) :
    (∑ i, w i) = (∑ i, (w (p.hi i) + w (p.lo i))) + p.rep w :=
  p.sorted.total w

lemma count : Fintype.card ι = 2*p.k + (if p.last.isSome then 1 else 0) := by
  have h := p.total (fun _ => (1:ℕ))
  unfold rep at h
  cases hl : p.last <;> simp [hl] at h ⊢ <;> omega

lemma odd : p.last.isSome ↔ Odd (Fintype.card ι) := by
  rw [p.count, Nat.odd_iff]
  cases hl : p.last <;> simp

lemma ordered (i j : Fin p.k) (hij : i < j) : B (p.hi i) ≤ B (p.lo j) :=
  p.sorted.ordered i j hij

lemma largest {z : ι} (hz : p.last = some z) (x : ι) : B x ≤ B z :=
  p.sorted.largest z hz x (mem_univ x)

lemma rep_bound : 0 ≤ p.rep B ∧ p.rep B ≤ 1 := by
  unfold rep
  cases p.last with
  | none => simp
  | some i => exact p.hB i

lemma gap_bound (i : Fin p.k) : 0 ≤ p.gap i ∧ p.gap i ≤ 1 :=
  ⟨sub_nonneg.mpr (p.sorted.members.1 i).2.2,
    (sub_le_self _ (p.hB (p.lo i)).1).trans (p.hB (p.hi i)).2⟩

lemma gap_sum : (∑ i, p.gap i) ≤ p.last.elim 1 B := by
  simpa only [sub_zero, gap, diff] using p.sorted.gaps 0 zero_le_one (fun i _ => p.hB i)

lemma gap_sum_abs : (∑ i, |p.gap i|) ≤ p.last.elim 1 B := by
  simpa only [abs_of_nonneg (p.gap_bound _).1] using p.gap_sum

lemma gap_sum_le_one : (∑ i, p.gap i) ≤ 1 := by
  apply p.gap_sum.trans
  cases p.last with
  | none => exact le_rfl
  | some z => exact (p.hB z).2

lemma gap_sum_le_rep (h : Odd (Fintype.card ι)) :
    (∑ i, p.gap i) ≤ p.rep B := by
  apply p.gap_sum.trans
  have he := p.odd.mpr h
  unfold rep
  cases hl : p.last <;> simp [hl] at he ⊢

def lift (ε : Fin p.k → Bool) (z : Bool) : ι → Bool :=
  Classical.choose (p.sorted.signs ε z)

@[simp] lemma lift_hi (ε : Fin p.k → Bool) (z : Bool) (i : Fin p.k) :
    p.lift ε z (p.hi i) = ε i :=
  ((Classical.choose_spec (p.sorted.signs ε z)).1 i).1

@[simp] lemma lift_lo (ε : Fin p.k → Bool) (z : Bool) (i : Fin p.k) :
    p.lift ε z (p.lo i) = !(ε i) :=
  ((Classical.choose_spec (p.sorted.signs ε z)).1 i).2

lemma lift_last (ε : Fin p.k → Bool) (z : Bool) {j : ι} (h : p.last = some j) :
    p.lift ε z j = z :=
  (Classical.choose_spec (p.sorted.signs ε z)).2 j h

lemma rep_lift {E : Type*} [AddCommGroup E] [Module ℝ E] (ε : Fin p.k → Bool)
    (z : Bool) (w : ι → E) :
    p.rep (fun i => bandSign (p.lift ε z i) • w i) = bandSign z • p.rep w := by
  unfold rep
  cases he : p.last with
  | none => simp
  | some j => simp [p.lift_last ε z he]

lemma lift_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (ε : Fin p.k → Bool)
    (z : Bool) (w : ι → E) :
    (∑ i, bandSign (p.lift ε z i) • w i) =
      bandSign z • p.rep w + ∑ j, bandSign (ε j) • (w (p.hi j) - w (p.lo j)) := by
  rw [p.total, p.rep_lift, add_comm]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i _
  simp [sub_eq_add_neg]

lemma lift_sum_real (ε : Fin p.k → Bool) (z : Bool) (w : ι → ℝ) :
    (∑ i, bandSign (p.lift ε z i) * w i) =
      bandSign z * p.rep w + ∑ j, bandSign (ε j) * p.diff w j := by
  simpa only [smul_eq_mul, diff] using p.lift_sum ε z w

lemma rep_one : p.rep (fun _ => (1:ℝ)) = if Odd (Fintype.card ι) then 1 else 0 := by
  cases hl : p.last <;> simp [rep, ← p.odd, hl]

lemma lift_count (ε : Fin p.k → Bool) (z : Bool) :
    (∑ i, bandSign (p.lift ε z i)) = bandSign z * (if Odd (Fintype.card ι) then 1 else 0) := by
  simpa [p.rep_one, diff] using p.lift_sum_real ε z (fun _ => 1)

end GrandOrder
end Arbor
end
end

section
noncomputable section
namespace Arbor

def grandBit (n : ℕ) : ℝ := if Odd n then 1 else 0

lemma grandBit_eq_mod (n : ℕ) : grandBit n = ((n % 2 : ℕ) : ℝ) := by
  unfold grandBit
  by_cases h : Odd n
  · rw [ite_eq_left h, Nat.odd_iff.mp h, Nat.cast_one]
  · rw [ite_eq_right h, Nat.not_odd_iff.mp h, Nat.cast_zero]

end Arbor
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.GrandOrder

variable {ι : Type*} [Fintype ι] {B : ι → ℝ} (p : GrandOrder B)

lemma rep_zero {E : Type*} [Zero E] (w : ι → E) (h : ¬Odd (Fintype.card ι)) :
    p.rep w = 0 := by
  have hh := mt p.odd.mp h
  unfold rep
  cases hl : p.last <;> simp [hl] at hh ⊢

lemma sum_gap_abs (ε : Fin p.k → Bool) :
    |∑ j, bandSign (ε j) * p.gap j| ≤ ∑ j, p.gap j := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_bandSign, one_mul, abs_of_nonneg (p.gap_bound j).1]

def turn (ε : Fin p.k → Bool) (z : Bool) : Bool :=
  if Odd (Fintype.card ι) then z else decide ((∑ j, bandSign (ε j) * p.gap j) ≤ 0)

def recover (ε : Fin p.k → Bool) (z : Bool) (i : ι) : Bool :=
  p.turn ε z == p.lift ε z i

lemma turn_odd (ε : Fin p.k → Bool) (z : Bool) (h : Odd (Fintype.card ι)) :
    p.turn ε z = z := by simp [turn,h]

lemma turn_rep {E : Type*} [AddCommGroup E] [Module ℝ E] (ε : Fin p.k → Bool)
    (z : Bool) (w : ι → E) : bandSign (p.turn ε z) • p.rep w = bandSign z • p.rep w := by
  by_cases h : Odd (Fintype.card ι)
  · rw [p.turn_odd ε z h]
  · simp [p.rep_zero w h]

lemma turn_count (ε : Fin p.k → Bool) (z : Bool) :
    bandSign (p.turn ε z) * grandBit (Fintype.card ι) =
      bandSign z * grandBit (Fintype.card ι) := by
  by_cases h : Odd (Fintype.card ι)
  · rw [p.turn_odd ε z h]
  · simp [grandBit,h]

lemma recover_sign (ε : Fin p.k → Bool) (z : Bool) (i : ι) :
    bandSign (p.recover ε z i) = bandSign (p.turn ε z) * bandSign (p.lift ε z i) :=
  bandSign_mul _ _

lemma turn_recover (ε : Fin p.k → Bool) (z : Bool) (i : ι) :
    bandSign (p.turn ε z) * bandSign (p.recover ε z i) = bandSign (p.lift ε z i) := by
  rw [p.recover_sign]
  cases p.turn ε z <;> simp

lemma recover_count (ε : Fin p.k → Bool) (z : Bool) :
    ∑ i, bandSign (p.recover ε z i) = grandBit (Fintype.card ι) := by
  simp only [p.recover_sign, ← mul_sum, p.lift_count, grandBit]
  by_cases h : Odd (Fintype.card ι)
  · rw [p.turn_odd ε z h]
    cases z <;> simp
  · simp [h]

lemma lift_value (ε : Fin p.k → Bool) (z : Bool) :
    (∑ i, bandSign (p.lift ε z i) * B i) =
      bandSign z * p.rep B + ∑ j, bandSign (ε j) * p.gap j :=
  p.lift_sum_real ε z B

lemma recover_interval (ε : Fin p.k → Bool) (z : Bool) :
    (∑ i, bandSign (p.recover ε z i) * B i) ∈
      Set.Icc (grandBit (Fintype.card ι) - 1) (2 * grandBit (Fintype.card ι)) := by
  have hv : (∑ i, bandSign (p.recover ε z i) * B i) =
      bandSign (p.turn ε z) * (∑ i, bandSign (p.lift ε z i) * B i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [p.recover_sign, mul_assoc]
  rw [hv, p.lift_value, Set.mem_Icc, grandBit]
  by_cases h : Odd (Fintype.card ι)
  · rw [ite_eq_left h, p.turn_odd ε z h]
    obtain ⟨hl,hr⟩ := abs_le.mp ((p.sum_gap_abs ε).trans (p.gap_sum_le_rep h))
    have hb := p.rep_bound.2
    cases z <;> simp only [bandSign_true, bandSign_false] <;>
      constructor <;> linarith only [hl,hr,hb]
  · rw [ite_eq_right h, p.rep_zero B h, mul_zero, zero_add, turn, ite_eq_right h]
    obtain ⟨hl,hr⟩ := abs_le.mp ((p.sum_gap_abs ε).trans p.gap_sum_le_one)
    by_cases he : (∑ j, bandSign (ε j) * p.gap j) ≤ 0
    · rw [decide_eq_true he, bandSign_true]
      constructor <;> linarith only [hl,he]
    · rw [decide_eq_false he, bandSign_false]
      constructor <;> linarith only [hr,he]

lemma turn_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (ε : Fin p.k → Bool)
    (z : Bool) (w : ι → E) :
    bandSign (p.turn ε z) • (∑ i, bandSign (p.recover ε z i) • w i) =
      bandSign z • p.rep w + ∑ j, bandSign (ε j) • p.diff w j := by
  rw [smul_sum, ← show (∑ i, bandSign (p.lift ε z i) • w i) =
      bandSign z • p.rep w + ∑ j, bandSign (ε j) • p.diff w j from p.lift_sum ε z w]
  exact sum_congr rfl fun i _ => by rw [smul_smul, p.turn_recover]

lemma turn_value (ε : Fin p.k → Bool) (z : Bool) :
    bandSign (p.turn ε z) * (∑ i, bandSign (p.recover ε z i) * B i) =
      bandSign z * p.rep B + ∑ j, bandSign (ε j) * p.gap j := by
  simpa only [smul_eq_mul, gap] using p.turn_sum ε z B

lemma energy {E : Type*} [NormedAddCommGroup E] (w : ι → E) :
    2*‖p.rep w‖^2 + (∑ j, ‖p.diff w j‖^2) ≤ 2 * ∑ i, ‖w i‖^2 := by
  have he : p.rep (fun i => ‖w i‖^2) = ‖p.rep w‖^2 := by
    unfold rep
    cases p.last <;> simp
  rw [p.total (fun i => ‖w i‖^2), he, mul_add, add_comm (2 * _), mul_sum]
  refine add_le_add ?_ le_rfl
  refine sum_le_sum fun j _ => ?_
  unfold diff
  have h := norm_sub_le (w (p.hi j)) (w (p.lo j))
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [hs, sq_nonneg (‖w (p.hi j)‖ - ‖w (p.lo j)‖)]

end Arbor.GrandOrder
end
end

section
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace Arbor
namespace Band

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma select (p q : E) :
    ∃ b : Bool, ‖p + bandSign b • q‖^2 ≤ ‖p‖^2 + ‖q‖^2 := by
  rcases le_total ⟪p,q⟫_ℝ 0 with h|h
  · refine ⟨true, ?_⟩
    rw [bandSign_true, one_smul, norm_add_sq_real]
    linarith
  · refine ⟨false, ?_⟩
    rw [bandSign_false, neg_one_smul ℝ, ← sub_eq_add_neg, norm_sub_sq_real]
    linarith

private lemma fixed (p q : E) (b : Bool) :
    ‖p + bandSign b • q‖^2 ≤ 2*‖p‖^2 + 2*‖q‖^2 := by
  have h := parallelogram_law_with_norm ℝ p q
  cases b
  · rw [bandSign_false, neg_one_smul ℝ, ← sub_eq_add_neg]
    linarith only [h, sq_nonneg ‖p+q‖]
  · rw [bandSign_true, one_smul]
    linarith only [h, sq_nonneg ‖p-q‖]

private lemma update_sum {X : Type*} [AddCommGroup X] [Module ℝ X]
    (x : ι → X) {s : Finset ι} {i : ι} (hi : i ∈ s) (b : ι → Bool) (r : Bool) :
    (∑ k ∈ s, bandSign (Function.update b i r k) • x k) =
      bandSign r • x i + ∑ k ∈ s.erase i, bandSign (b k) • x k := by
  rw [← add_sum_erase _ _ hi, Function.update_self]
  exact congrArg (_ + ·) (sum_congr rfl (fun k hk => by
    rw [Function.update_of_ne (mem_erase.mp hk).1]))

private lemma update_pair {X : Type*} [AddCommGroup X] [Module ℝ X]
    (x : ι → X) {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i)
    (b : ι → Bool) (r : Bool) :
    (∑ k ∈ s, bandSign (Function.update (Function.update b j (!r)) i r k) • x k) =
      (∑ k ∈ (s.erase i).erase j, bandSign (b k) • x k) + bandSign r • (x i - x j) := by
  rw [update_sum x hi, update_sum x hj, bandSign_not, neg_smul, smul_sub]
  abel

private def Free (a : ι → ℝ) (w : ι → E) (s : Finset ι) (d : ℝ) : Prop :=
  ∀ p : E, ∃ b : ι → Bool,
    |∑ i ∈ s, bandSign (b i) * a i| ≤ d ∧
    ‖p + ∑ i ∈ s, bandSign (b i) • w i‖^2 ≤ ‖p‖^2 + 2*∑ i ∈ s, ‖w i‖^2

private lemma free_empty (a : ι → ℝ) (w : ι → E) : Free a w ∅ 0 := by
  intro p
  exact ⟨fun _ => true, by simp, by simp⟩

private lemma free_single (a : ι → ℝ) (w : ι → E) (i : ι) (ha : 0 ≤ a i) :
    Free a w {i} (a i) := by
  intro p
  obtain ⟨r,hr⟩ := select p (w i)
  refine ⟨fun _ => r, ?_, ?_⟩
  · simp [abs_mul, abs_of_nonneg ha]
  · rw [sum_singleton, sum_singleton]
    linarith only [hr, sq_nonneg ‖w i‖]

private lemma free_pair (a : ι → ℝ) (w : ι → E) {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s.erase i) (hij : a j ≤ a i) {d : ℝ}
    (h : Free a w ((s.erase i).erase j) d) :
    Free a w s (d + (a i-a j)) := by
  intro p
  obtain ⟨b,hb,hw⟩ := h p
  obtain ⟨r,hr⟩ := select
    (p + ∑ k ∈ (s.erase i).erase j, bandSign (b k) • w k) (w i-w j)
  refine ⟨Function.update (Function.update b j (!r)) i r, ?_, ?_⟩
  · have he := update_pair a hi hj b r
    simp only [smul_eq_mul] at he
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_bandSign, one_mul, abs_of_nonneg (sub_nonneg.mpr hij)]
    exact add_le_add hb le_rfl
  · have hq : ‖w i - w j‖^2 ≤ 2*‖w i‖^2 + 2*‖w j‖^2 := by
      simpa only [bandSign_false, neg_one_smul, sub_eq_add_neg] using fixed (w i) (w j) false
    rw [update_pair w hi hj b r, ← add_assoc]
    rw [← add_sum_erase s (fun k => ‖w k‖^2) hi,
      ← add_sum_erase (s.erase i) (fun k => ‖w k‖^2) hj]
    linarith only [hr,hw,hq]

private lemma alternating (a : ι → ℝ) (w : ι → E) (s : Finset ι)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hs : s.Nonempty) :
    ∃ i ∈ s, (∀ j ∈ s, a j ≤ a i) ∧ ∃ d : ℝ, 0 ≤ d ∧ d ≤ a i ∧
      Free a w s d ∧ Free a w (s.erase i) (a i-d) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨i,hi,hmax⟩ := exists_max_image s a hs
    refine ⟨i,hi,hmax,?_⟩
    by_cases h : (s.erase i).Nonempty
    · obtain ⟨j,hj,_,e,he,hej,hsub,hrest⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun k hk => ha k (mem_erase.mp hk).2) h
      have hji := hmax j (mem_erase.mp hj).2
      refine ⟨a i-e,by linarith,by linarith,?_,?_⟩
      · rw [show a i-e = a j-e+(a i-a j) by ring]
        exact free_pair a w hi hj hji hrest
      · rwa [sub_sub_cancel]
    · have h0 := not_nonempty_iff_eq_empty.mp h
      have eq : s = {i} := by
        calc
          s = insert i (s.erase i) := (insert_erase hi).symm
          _ = {i} := by rw [h0]; rfl
      refine ⟨a i,ha i hi,le_rfl,?_,?_⟩
      · rw [eq]
        exact free_single a w i (ha i hi)
      · rw [h0, sub_self]
        exact free_empty a w

private lemma reserve (a : ι → ℝ) (w : ι → E) (p : E)
    {s : Finset ι} {i : ι} (hi : i ∈ s) (r : Bool)
    {d : ℝ} (h : Free a w (s.erase i) (a i-d)) :
    ∃ b : ι → Bool,
      |(∑ k ∈ s, bandSign (b k) * a k) - bandSign r * a i| ≤ a i-d ∧
      ‖p + ∑ k ∈ s, bandSign (b k) • w k‖^2 ≤
        2*‖p‖^2 + 2*∑ k ∈ s, ‖w k‖^2 := by
  obtain ⟨b,hb,hw⟩ := h (p + bandSign r • w i)
  refine ⟨Function.update b i r, ?_, ?_⟩
  · have he := update_sum a hi b r
    simp only [smul_eq_mul] at he
    rw [he, add_sub_cancel_left]
    exact hb
  · rw [update_sum w hi b r, ← add_assoc,
      ← add_sum_erase s (fun k => ‖w k‖^2) hi]
    linarith only [hw,fixed p (w i) r]

end Band

theorem choose_band_on {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (w : ι → E) (w₀ : E) (l : ℝ) (hl : l ≤ 0) (hr : 0 ≤ l+2) :
    ∃ b : ι → Bool,
      (∑ i ∈ s, bandSign (b i) * a i) ∈ Set.Icc l (l+2) ∧
      ‖w₀ + ∑ i ∈ s, bandSign (b i) • w i‖^2 ≤
        2*‖w₀‖^2 + 2*∑ i ∈ s, ‖w i‖^2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · subst s
    refine ⟨fun _ => true, ?_, ?_⟩
    · simpa only [sum_empty] using (show (0:ℝ) ∈ Set.Icc l (l+2) from ⟨hl,hr⟩)
    · simp only [sum_empty, add_zero, mul_zero]
      linarith only [sq_nonneg ‖w₀‖]
  obtain ⟨i,hi,_,d,hd,_,hfree,hlast⟩ := Band.alternating a w s (fun j hj => (ha j hj).1) h
  have ha1 := (ha i hi).2
  by_cases hleft : -l < d
  · obtain ⟨b,hb,hw⟩ := Band.reserve a w w₀ hi true hlast
    rw [bandSign_true, one_mul, abs_le] at hb
    exact ⟨b,⟨by linarith, by linarith⟩,hw⟩
  by_cases hright : l+2 < d
  · obtain ⟨b,hb,hw⟩ := Band.reserve a w w₀ hi false hlast
    rw [bandSign_false, neg_one_mul, abs_le] at hb
    exact ⟨b,⟨by linarith, by linarith⟩,hw⟩
  obtain ⟨b,hb,hw⟩ := hfree w₀
  rw [abs_le] at hb
  exact ⟨b,⟨by linarith, by linarith⟩, by linarith only [hw,sq_nonneg ‖w₀‖]⟩

theorem choose_band {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (w : ι → E) (w₀ : E) (l : ℝ) (hl : l ≤ 0) (hr : 0 ≤ l+2) :
    ∃ b : ι → Bool,
      (∑ i, bandSign (b i) * a i) ∈ Set.Icc l (l+2) ∧
      ‖w₀ + ∑ i, bandSign (b i) • w i‖^2 ≤
        2*‖w₀‖^2 + 2*∑ i, ‖w i‖^2 :=
  choose_band_on univ a (fun i _ => ha i) w w₀ l hl hr

end Arbor
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.GrandJoint

variable {I : Type*} [Fintype I]

lemma choose_joint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : I → ℕ) (n : ℕ) (a : ∀ i, Fin (k i) → ℝ) (b : Fin n → ℝ)
    (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1)
    (v : ∀ i, Fin (k i) → E) (w : Fin n → E) (w₀ : E)
    (l : ℝ) (hl : l ≤ 0) (hr : 0 ≤ l+2) :
    ∃ (ε : ∀ i, Fin (k i) → Bool) (δ : Fin n → Bool),
      (∑ j, bandSign (δ j) * b j) + (∑ i, ∑ j, bandSign (ε i j) * a i j) ∈
        Set.Icc l (l+2) ∧
      ‖w₀ + ((∑ j, bandSign (δ j) • w j) + ∑ i, ∑ j, bandSign (ε i j) • v i j)‖^2 ≤
        2*‖w₀‖^2 + 2*((∑ j, ‖w j‖^2) + ∑ i, ∑ j, ‖v i j‖^2) := by
  let f : Fin n ⊕ (Σ i, Fin (k i)) → ℝ := Sum.elim b (fun j => a j.1 j.2)
  let g : Fin n ⊕ (Σ i, Fin (k i)) → E := Sum.elim w (fun j => v j.1 j.2)
  have hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := by
    rintro (j|⟨i,j⟩)
    · exact hb j
    · exact ha i j
  obtain ⟨s,h₁,h₂⟩ := choose_band f hf g w₀ l hl hr
  refine ⟨fun i j => s (.inr ⟨i,j⟩), fun j => s (.inl j), ?_, ?_⟩
  · rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h₁
    exact h₁
  · simp only [Fintype.sum_sum_type, Fintype.sum_sigma] at h₂
    exact h₂

abbrev OddGroup (J : I → Type*) [∀ i, Fintype (J i)] :=
  {i : I // Odd (Fintype.card (J i))}

variable {J : I → Type*} [∀ i, Fintype (J i)]
  {B : ∀ i, J i → ℝ} (p : ∀ i, GrandOrder (B i))

lemma odd_sum {E : Type*} [AddCommMonoid E] (w : I → E)
    (h : ∀ i, ¬Odd (Fintype.card (J i)) → w i = 0) :
    (∑ i, w i) = ∑ i : OddGroup J, w i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => Odd (Fintype.card (J i))) w]
  rw [sum_eq_zero (s := univ (α := {i : I // ¬Odd (Fintype.card (J i))}))
    (fun i _ => h i.val i.property), add_zero]

def extend (z : OddGroup J → Bool) (i : I) : Bool :=
  if h : Odd (Fintype.card (J i)) then z ⟨i,h⟩ else true

omit [Fintype I] in
@[simp] lemma extend_val (z : OddGroup J → Bool) (i : OddGroup J) :
    extend z i.val = z i := by simp [extend,i.property]

lemma bit_sum (z : OddGroup J → Bool) :
    (∑ i, bandSign (extend z i) * grandBit (Fintype.card (J i))) =
      ∑ i, bandSign (z i) := by
  rw [odd_sum (J := J) _ (fun i hi => by simp [grandBit,hi])]
  exact sum_congr rfl fun i _ => by simp [grandBit,i.property]

include p in
lemma bit_odd_group :
    grandBit (Fintype.card (OddGroup J)) = grandBit (∑ i, Fintype.card (J i)) := by
  have hc : (∑ i, Fintype.card (J i)) =
      2*(∑ i, (p i).k) + Fintype.card (OddGroup J) := by
    calc
      _ = ∑ i, (2*(p i).k + if Odd (Fintype.card (J i)) then 1 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        simpa only [(p i).odd] using (p i).count
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, odd_sum (J := J)
          (fun i => if Odd (Fintype.card (J i)) then (1:ℕ) else 0)
          (fun i h => by simp [h])]
        have he : ∀ i : OddGroup J, (if Odd (Fintype.card (J i.val)) then (1:ℕ) else 0) = 1 :=
          fun i => ite_eq_left i.property
        simp only [he, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [grandBit_eq_mod, grandBit_eq_mod, hc]
  congr 1
  omega

def reps {E : Type*} [Zero E] (w : ∀ i, J i → E) (i : OddGroup J) : E :=
  (p i.val).rep (w i.val)

omit [Fintype I] in
lemma rep_bound (i : OddGroup J) :
    0 ≤ reps p B i ∧ reps p B i ≤ 1 :=
  (p i.val).rep_bound

lemma rep_weight {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ∀ i, J i → E) (z : OddGroup J → Bool) :
    (∑ i, bandSign (extend z i) • (p i).rep (w i)) = ∑ i, bandSign (z i) • reps p w i := by
  rw [odd_sum (J := J) _ (fun i hi => by rw [(p i).rep_zero (w i) hi, smul_zero])]
  exact sum_congr rfl fun i _ => by rw [extend_val]; rfl

lemma rep_energy {E : Type*} [NormedAddCommGroup E] (w : ∀ i, J i → E) :
    (∑ i, ‖(p i).rep (w i)‖^2) = ∑ i, ‖reps p w i‖^2 := by
  rw [odd_sum (J := J) _ (fun i hi => by rw [(p i).rep_zero (w i) hi]; simp)]
  rfl

end Arbor.GrandJoint
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor.GrandJoint

variable {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
  {B : ∀ i, J i → ℝ} (p : ∀ i, GrandOrder (B i)) (r : GrandOrder (reps p B))

def turns (ε : ∀ i, Fin (p i).k → Bool) (δ : Fin r.k → Bool) (i : I) :=
  (p i).turn (ε i) (extend (J := J) (r.lift δ true) i)

def locals (ε : ∀ i, Fin (p i).k → Bool) (δ : Fin r.k → Bool) (i : I) :=
  (p i).recover (ε i) (extend (J := J) (r.lift δ true) i)

lemma group_count (ε : ∀ i, Fin (p i).k → Bool) (δ : Fin r.k → Bool) :
    (∑ i, bandSign (turns p r ε δ i) * grandBit (Fintype.card (J i))) =
      grandBit (∑ i, Fintype.card (J i)) := by
  unfold turns
  simp_rw [GrandOrder.turn_count]
  rw [bit_sum, r.lift_count, bandSign_true, one_mul, ← bit_odd_group p]
  rfl

lemma group_vector {E : Type*} [AddCommGroup E] [Module ℝ E] (w : ∀ i, J i → E)
    (ε : ∀ i, Fin (p i).k → Bool) (δ : Fin r.k → Bool) :
    (∑ i, bandSign (turns p r ε δ i) •
      (∑ j, bandSign (locals p r ε δ i j) • w i j)) =
      r.rep (reps p w) + ((∑ j, bandSign (δ j) • r.diff (reps p w) j) +
        ∑ i, ∑ j, bandSign (ε i j) • (p i).diff (w i) j) := by
  unfold turns locals
  simp_rw [GrandOrder.turn_sum]
  rw [sum_add_distrib, rep_weight, r.lift_sum, bandSign_true, one_smul, add_assoc]
  rfl

lemma group_value (ε : ∀ i, Fin (p i).k → Bool) (δ : Fin r.k → Bool) :
    (∑ i, bandSign (turns p r ε δ i) * (∑ j, bandSign (locals p r ε δ i j) * B i j)) =
      r.rep (reps p B) + ((∑ j, bandSign (δ j) * r.gap j) +
        ∑ i, ∑ j, bandSign (ε i j) * (p i).gap j) := by
  simpa only [smul_eq_mul, GrandOrder.gap] using group_vector p r B ε δ

lemma group_energy {E : Type*} [NormedAddCommGroup E] (w : ∀ i, J i → E) :
    2*‖r.rep (reps p w)‖^2 + 2*((∑ j, ‖r.diff (reps p w) j‖^2) +
      ∑ i, ∑ j, ‖(p i).diff (w i) j‖^2) ≤ 4 * ∑ i, ∑ j, ‖w i j‖^2 := by
  have hh := sum_le_sum (s := univ) (fun i _ => (p i).energy (w i))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, rep_energy] at hh
  linarith only [hh, r.energy (reps p w), sq_nonneg ‖r.rep (reps p w)‖]

def direction (b t : ℝ) : Bool := decide (b = 1 ∨ t ≤ 0)

lemma direction_bit {b : ℝ} (hb : b = 0 ∨ b = 1) (t : ℝ) :
    bandSign (direction b t) * b = b := by
  rcases hb with rfl|rfl <;> simp [direction]

lemma direction_interval {b t : ℝ} (hb : b = 0 ∨ b = 1)
    (ht : t ∈ Set.Icc (b-1) (b+1)) :
    bandSign (direction b t) * t ∈ Set.Icc (b-1) (2*b) := by
  rcases hb with rfl|rfl
  · rw [Set.mem_Icc] at ht ⊢
    by_cases h : t ≤ 0
    · simp [direction,h]
      linarith
    · simp [direction,h]
      constructor <;> linarith
  · simpa [direction,show (1:ℝ) + 1 = 2 by norm_num] using ht

lemma sign_flip_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Bool) (t : I → Bool) (w : I → E) :
    ‖∑ i, bandSign (a == t i) • w i‖ = ‖∑ i, bandSign (t i) • w i‖ := by
  simp only [bandSign_mul, mul_smul, ← smul_sum]
  rw [norm_smul, Real.norm_eq_abs, abs_bandSign, one_mul]

lemma sign_flip_real (a : Bool) (t : I → Bool) (w : I → ℝ) :
    (∑ i, bandSign (a == t i) * w i) = bandSign a * ∑ i, bandSign (t i) * w i := by
  simp only [bandSign_mul, mul_assoc, mul_sum]

end Arbor.GrandJoint
end
end

section
noncomputable section
open scoped Classical
open Finset
namespace Arbor

open GrandJoint in

theorem grand_order_groups {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ∀ i, J i → ℝ) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (w : ∀ i, J i → E) :
    ∃ (s : ∀ i, J i → Bool) (t : I → Bool),
      (∀ i, (∑ j, bandSign (s i j)) = grandBit (Fintype.card (J i))) ∧
      (∑ i, bandSign (t i) * grandBit (Fintype.card (J i))) =
        grandBit (∑ i, Fintype.card (J i)) ∧
      (∀ i, (∑ j, bandSign (s i j) * B i j) ∈
        Set.Icc (grandBit (Fintype.card (J i))-1) (2*grandBit (Fintype.card (J i)))) ∧
      (∑ i, bandSign (t i) * (∑ j, bandSign (s i j) * B i j)) ∈
        Set.Icc (grandBit (∑ i, Fintype.card (J i))-1) (2*grandBit (∑ i, Fintype.card (J i))) ∧
      ‖∑ i, bandSign (t i) • (∑ j, bandSign (s i j) • w i j)‖^2 ≤
        4 * ∑ i, ∑ j, ‖w i j‖^2 := by
  let p (i : I) : GrandOrder (B i) := Classical.choice (GrandOrder.exists_order (B i) (hB i))
  let r := Classical.choice (GrandOrder.exists_order (reps p B) (rep_bound p))
  let b := grandBit (∑ i, Fintype.card (J i))
  have hb : b = 0 ∨ b = 1 := by unfold b grandBit; split <;> simp
  let x := r.rep (reps p B)
  have hx : 0 ≤ x ∧ x ≤ 1 := r.rep_bound
  have hl : b-1-x ≤ 0 := by rcases hb with h|h <;> linarith
  have hr : 0 ≤ b-1-x+2 := by rcases hb with h|h <;> linarith
  obtain ⟨ε,δ,hv,hw⟩ := choose_joint (fun i => (p i).k) r.k
    (fun i => (p i).gap) r.gap (fun i => (p i).gap_bound) r.gap_bound
    (fun i => (p i).diff (w i)) (r.diff (reps p w)) (r.rep (reps p w)) (b-1-x) hl hr
  let s := locals p r ε δ
  let t := turns p r ε δ
  let G := ∑ i, bandSign (t i) * (∑ j, bandSign (s i j) * B i j)
  have hg : G ∈ Set.Icc (b-1) (b+1) := by
    unfold G t s
    rw [group_value, Set.mem_Icc]
    change x + _ ∈ Set.Icc (b-1) (b+1)
    rw [Set.mem_Icc] at hv ⊢
    constructor <;> linarith only [hv.1,hv.2]
  refine ⟨s, fun i => direction b G == t i, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (p i).recover_count (ε i) (extend (J := J) (r.lift δ true) i)
  · rw [sign_flip_real]
    unfold t
    rw [group_count]
    exact direction_bit hb G
  · exact fun i => (p i).recover_interval (ε i) (extend (J := J) (r.lift δ true) i)
  · rw [sign_flip_real]
    exact direction_interval hb hg
  · rw [sign_flip_vector]
    unfold t s
    rw [group_vector]
    exact hw.trans (group_energy p r w)

end Arbor
end
end

section
noncomputable section
namespace Arbor

namespace Energy

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem coord_sum {U J : Type*} [Fintype U] [Fintype J]
    (v : U → PiLp 2 (fun _ : J => E)) (j : J) :
    (∑ i, v i) j = ∑ i, v i j := by
  classical
  let h (s : Finset U) : (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,PiLp.add_apply,ih]
  exact h Finset.univ

variable [Fintype I] [DecidableEq I]

def packet (r s : ℝ) (i : I) (w : E) : PiLp 2 (fun _ : Option I => E) :=
  WithLp.toLp 2 (fun a => a.elim (r • w) (fun j => if i = j then s • w else 0))

theorem single_energy (r s : ℝ) (i : I) (w : E) :
    ‖packet r s i w‖ ^ 2 = (r^2+s^2)*‖w‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  simp only [packet, PiLp.toLp_apply, Option.elim_none, Option.elim_some]
  simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, apply_ite (fun x : E => ‖x‖^2)]
  ring

theorem dual_energy (r s : ℝ) (w : I → E) (t : I → Bool) :
    ‖∑ i, bandSign (t i) • packet r s i (w i)‖^2 =
    r^2 * ‖∑ i, bandSign (t i) • w i‖^2 + s^2 * ∑ i, ‖w i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  have hn : (∑ i, bandSign (t i) • packet r s i (w i)) none =
      r • ∑ i, bandSign (t i) • w i := by
    rw [coord_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
  have hs (j : I) : (∑ i, bandSign (t i) • packet r s i (w i)) (some j) =
      bandSign (t j) • (s • w j) := by
    rw [coord_sum, Finset.sum_eq_single j]
    · simp [packet]
    · intro i _ hi
      simp [packet,hi]
    · simp
  simp only [hn,hs,norm_smul,Real.norm_eq_abs,abs_bandSign,one_mul,mul_pow,sq_abs,
    Finset.mul_sum]

theorem packet_sum {U : Type*} [Fintype U] (r s : ℝ) (i : I) (w : U → E)
    (b : U → Bool) :
    (∑ j, bandSign (b j) • packet r s i (w j)) =
      packet r s i (∑ j, bandSign (b j) • w j) := by
  ext a
  rw [coord_sum]
  cases a with
  | none =>
    simp only [packet,PiLp.toLp_apply,Option.elim_none,PiLp.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  | some k =>
    by_cases hk : i = k
    · simp only [packet,PiLp.toLp_apply,Option.elim_some,PiLp.smul_apply,hk,ite_true,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    · simp [packet,hk]

theorem combine_energy {J : I → Type*} [∀ i, Fintype (J i)]
    (r s : ℝ) (w : ∀ i, J i → E) (a : ∀ i, J i → Bool) (b : I → Bool)
    (h : ‖∑ i, bandSign (b i) • (∑ j, bandSign (a i j) • packet r s i (w i j))‖^2 ≤
        4 * ∑ i, ∑ j, ‖packet r s i (w i j)‖^2) :
    r^2 * ‖∑ i, bandSign (b i) • (∑ j, bandSign (a i j) • w i j)‖^2 +
      s^2 * ∑ i, ‖∑ j, bandSign (a i j) • w i j‖^2 ≤
      4 * (r^2+s^2) * ∑ i, ∑ j, ‖w i j‖^2 := by
  simp only [packet_sum, single_energy] at h
  rw [dual_energy r s (fun i => ∑ j, bandSign (a i j) • w i j) b] at h
  simpa only [mul_assoc, Finset.mul_sum] using h

end Energy
end Arbor
end
end

section
noncomputable section
namespace Arbor

theorem grand_order_energy {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ∀ i, J i → ℝ) (hB : ∀ i j, 0 ≤ B i j ∧ B i j ≤ 1) (w : ∀ i, J i → E)
    (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    ∃ (s : ∀ i, J i → Bool) (t : I → Bool),
      (∀ i, (∑ j, bandSign (s i j)) = grandBit (Fintype.card (J i))) ∧
      (∑ i, bandSign (t i) * grandBit (Fintype.card (J i))) =
        grandBit (∑ i, Fintype.card (J i)) ∧
      (∀ i, (∑ j, bandSign (s i j) * B i j) ∈
        Set.Icc (grandBit (Fintype.card (J i))-1) (2*grandBit (Fintype.card (J i)))) ∧
      (∑ i, bandSign (t i) * (∑ j, bandSign (s i j) * B i j)) ∈
        Set.Icc (grandBit (∑ i, Fintype.card (J i))-1) (2*grandBit (∑ i, Fintype.card (J i))) ∧
      r * ‖∑ i, bandSign (t i) • (∑ j, bandSign (s i j) • w i j)‖^2 +
      d * ∑ i, ‖∑ j, bandSign (s i j) • w i j‖^2 ≤
        4 * (r+d) * ∑ i, ∑ j, ‖w i j‖^2 := by
  classical
  obtain ⟨s,t,h1,h2,h3,h4,h5⟩ := grand_order_groups B hB
    (fun i j => Energy.packet (Real.sqrt r) (Real.sqrt d) i (w i j))
  have h := Energy.combine_energy (Real.sqrt r) (Real.sqrt d) w s t h5
  rw [Real.sq_sqrt hr,Real.sq_sqrt hd] at h
  exact ⟨s,t,h1,h2,h3,h4,h⟩

theorem grand_budget {e g b u : ℝ}
    (h : ((1 + 4*(1+b)*(49/120:ℝ)^2/(1-4*(49/120:ℝ)^2))*e + b*g) ≤
       4*((1+4*(1+b)*(49/120:ℝ)^2/(1-4*(49/120:ℝ)^2))+b) * (u+(49/120:ℝ)^2*e)) :
    e + b*g ≤ (4*(1+b)/(1-4*(49/120:ℝ)^2))*u := by
  norm_num at h ⊢
  ring_nf at h ⊢
  linarith only [h]

end Arbor
end
end

section
noncomputable section
namespace Arbor
namespace Jet

def q : ℝ := 49/120

theorem q_pos : 0 < q := by norm_num [q]

theorem q_lt : q < 1 := by norm_num [q]

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def value {n : ℕ} (v : Vec n) (z : ℝ) : ℝ :=
  ∑ j : Fin n, v j * (z / q)^j.val

def Fit {n : ℕ} (f : ℝ → ℝ) (v : Vec n) : Prop :=
  ∀ z : ℝ, f z = f q + (z - q) * value v z

def slope (f : ℝ → ℝ) := (f q - f 0)/q

def line (f : ℝ → ℝ) (z : ℝ) := f 0 + z * slope f

def cap (f : ℝ → ℝ) (u : ℝ) := (slope f)^2 + q^2 * u

def Valid (f : ℝ → ℝ) (u : ℝ) : Prop :=
  0 ≤ u ∧ ∀ᶠ n : ℕ in Filter.atTop, ∃ v : Vec n, Fit f v ∧ ‖v‖^2 ≤ cap f u

def err (z : ℝ) := q^2 * z^2 * (q-z)/(q+z)

end Jet
end Arbor
end
end
end
