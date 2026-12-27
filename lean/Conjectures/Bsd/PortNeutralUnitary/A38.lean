import Conjectures.Bsd.PortNeutralUnitary.A37

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Tensor.Ten.lean
section
section
noncomputable section
section
variable {ι κ A B : Type*} [Monoid A] [Monoid B]
lemma PortAuxPortNeutralUnitary.List.prod_map_flatMap (l : List κ) (t : κ → List ι) (f : ι → A) :
    ((l.flatMap t).map f).prod = (l.map (fun i => ((t i).map f).prod)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.flatMap_cons, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, ih]

end
open Finset
namespace PortAuxPortNeutralUnitary.Finset
open Finset
open scoped Function
variable {ι κ A B : Type*} [Monoid A] [Monoid B]
variable {s t : Finset ι} {f g : ι → A}

def ten (s : Finset ι) (f : ι → A) : A :=
  (s.toList.map f).prod

lemma ten_congr (hst : s = t) (h : ∀ i ∈ t, f i = g i) :
    s.ten f = t.ten g := by
  subst s
  unfold ten
  rw [List.map_congr_left (g := g) (fun i hi => h i (mem_toList.mp hi))]

lemma ten_congr' (h : ∀ i ∈ s, f i = g i) :
    s.ten f = s.ten g := ten_congr rfl h

@[simp] lemma ten_empty (f : ι → A) : (∅ : Finset ι).ten f = 1 := by
  simp [ten]

@[simp] lemma ten_singleton (i : ι) (f : ι → A) :
    ({i} : Finset ι).ten f = f i := by simp [ten]

lemma ten_const (s : Finset ι) (a : A) : s.ten (fun _ => a) = a ^ s.card := by
  simp [ten, List.map_const']

@[simp] lemma ten_one (s : Finset ι) : s.ten (fun _ => (1 : A)) = 1 := by
  rw [ten_const, one_pow]

lemma toList_induction (s : Finset ι) (P : List ι → Prop) (nil : P []) (cons :
    ∀ i ∈ s, ∀ l : List ι, (∀ x ∈ l, x ∈ s) → i ∉ l → P l → P (i :: l)) :
    P s.toList := by
  suffices ∀ l : List ι, (∀ x ∈ l, x ∈ s) → l.Nodup → P l from
    this _ (fun _ => mem_toList.mp) (nodup_toList _)
  intro l
  induction l with
  | nil => intros; exact nil
  | cons i l ih =>
    intro h hl
    rw [List.nodup_cons] at hl
    have hs (x) (hx : x ∈ l) := h x (.tail _ hx)
    exact cons _ (h i (.head _)) l hs hl.1 (ih hs hl.2)

lemma ten_induction (p : A → Prop) (mul : ∀ a b, p a → p b → p (a*b)) (one : p 1)
    (base : ∀ i ∈ s, p (f i)) :
    p (s.ten f) := by
  refine s.toList_induction (fun l => p (l.map f).prod) one ?_
  intro i hi l _ _ hl
  simpa only [List.map_cons, List.prod_cons] using mul _ _ (base i hi) hl

lemma ten_induction₂ {g : ι → B} (p : A → B → Prop)
    (mul : ∀ a b c d, p a b → p c d → p (a*c) (b*d)) (one : p 1 1)
    (base : ∀ i ∈ s, p (f i) (g i)) :
    p (s.ten f) (s.ten g) := by
  refine s.toList_induction (fun l => p (l.map f).prod (l.map g).prod) one ?_
  intro i hi l _ _ hl
  simpa only [List.map_cons, List.prod_cons] using mul _ _ _ _ (base i hi) hl

lemma map_ten' (k : A → B) (one : k 1 = 1) (mul : ∀ a b, k (a*b) = k a * k b)
    (s : Finset ι) (f : ι → A) :
    k (s.ten f) = s.ten fun i => k (f i) := by
  refine ten_induction₂ (fun a b => k a = b) ?_ one fun _ _ => rfl
  rintro a _ c _ rfl rfl
  exact mul ..

lemma map_ten {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    (k : F) (s : Finset ι) (f : ι → A) :
    k (s.ten f) = s.ten fun i => k (f i) :=
  map_ten' k (map_one k) (map_mul k) s f

lemma commute_ten (a : A) (h : ∀ i ∈ s, Commute a (f i)) :
    Commute a (s.ten f) :=
  ten_induction (Commute a) (fun _ _ => Commute.mul_right) (Commute.one_right a) h

lemma ten_mul_ten
    (h : (s : Set ι).Pairwise fun i j => Commute (f i) (g j)) :
    s.ten f * s.ten g = s.ten (fun i => f i * g i) := by
  refine s.toList_induction (fun l =>
    (l.map f).prod * (l.map g).prod = (l.map (fun i => f i * g i)).prod) (by simp) ?_
  intro i hi l hs hn ih
  simp only [List.map_cons, List.prod_cons, ← ih]
  have hc : Commute (g i) (l.map f).prod := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact (h (hs j hj) hi (ne_of_mem_of_not_mem hj hn)).symm
  rw [hc.symm.mul_mul_mul_comm]

lemma ten_eq_noncommProd (hc : (s : Set ι).Pairwise (Commute on f)) :
    s.ten f = s.noncommProd f hc := by
  classical
  symm
  exact (noncommProd_congr (show s = s.toList.toFinset by simp)
    (fun _ _ => rfl) hc).trans (noncommProd_toFinset _ _ _ (nodup_toList _))

lemma ten_eq_prod {M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → M) :
    s.ten f = s.prod f :=
  (ten_eq_noncommProd (fun _ _ _ _ _ => Commute.all _ _)).trans (noncommProd_eq_prod ..)

lemma ten_of_perm {l : List ι} (hc : (s : Set ι).Pairwise (Commute on f))
    (hl : s.toList.Perm l) :
    s.ten f = (l.map f).prod := by
  apply (hl.map f).prod_eq'
  apply List.pairwise_map.mpr
  exact (nodup_toList s).imp_of_mem fun h₁ h₂ =>
    hc (mem_toList.mp h₁) (mem_toList.mp h₂)

lemma ten_cons {i : ι} (h : i ∉ s) (hc : (cons i s h : Set ι).Pairwise (Commute on f)) :
    (cons i s h).ten f = f i * s.ten f := by
  rw [ten_of_perm hc (toList_cons h), List.map_cons, List.prod_cons, ten]

lemma ten_insert [DecidableEq ι] {i : ι} (h : i ∉ s)
    (hc : ((insert i s : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (insert i s).ten f = f i * s.ten f := by
  rw [← cons_eq_insert _ _ h] at *
  exact ten_cons h hc

lemma ten_union [DecidableEq ι] (h : Disjoint s t)
    (hc : ((s ∪ t : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (s ∪ t).ten f = s.ten f * t.ten f := by
  rw [ten_eq_noncommProd hc, noncommProd_union_of_disjoint h,
    ← ten_eq_noncommProd, ← ten_eq_noncommProd]

lemma toList_perm_of_bijOn {t : Finset κ} {e : ι → κ} (he : Set.BijOn e s t) :
    (s.toList.map e).Perm t.toList := by
  have hn : (s.toList.map e).Nodup :=
    (nodup_toList _).map_on fun _ hx _ hy => he.injOn (mem_toList.mp hx) (mem_toList.mp hy)
  refine (List.perm_ext_iff_of_nodup hn (nodup_toList _)).mpr fun x => ?_
  simp only [List.mem_map, mem_toList]
  change x ∈ e '' (s : Set ι) ↔ x ∈ (t : Set κ)
  rw [he.image_eq]

lemma ten_bijOn {t : Finset κ} {g : κ → A} {e : ι → κ}
    (he : Set.BijOn e s t) (h : ∀ i ∈ s, f i = g (e i))
    (hc : (s : Set ι).Pairwise (Commute on f)) :
    s.ten f = t.ten g := by
  have hp := (toList_perm_of_bijOn he).map g
  rw [List.map_map] at hp
  have heq : s.toList.map f = s.toList.map (g ∘ e) :=
    List.map_congr_left fun i hi => h i (mem_toList.mp hi)
  rw [← heq] at hp
  apply hp.prod_eq'
  apply List.pairwise_map.mpr
  exact (nodup_toList s).imp_of_mem fun h₁ h₂ =>
    hc (mem_toList.mp h₁) (mem_toList.mp h₂)

lemma toList_perm_biUnion [DecidableEq ι] {s : Finset κ} {t : κ → Finset ι}
    (h : (s : Set κ).PairwiseDisjoint t) :
    (s.biUnion t).toList.Perm (s.toList.flatMap (fun i => (t i).toList)) := by
  rw [List.perm_ext_iff_of_nodup (nodup_toList _)]
  · simp
  apply List.nodup_flatten.mpr
  constructor
  · simp [nodup_toList]
  apply List.pairwise_map.mpr
  refine (nodup_toList _).imp_of_mem fun h₁ h₂ hne _ hx hy =>
    disjoint_left.mp (h (mem_toList.mp h₁) (mem_toList.mp h₂) hne)
      (mem_toList.mp hx) (mem_toList.mp hy)

lemma ten_biUnion [DecidableEq ι] {s : Finset κ} {t : κ → Finset ι}
    (h : (s : Set κ).PairwiseDisjoint t)
    (hc : ((s.biUnion t : Finset ι) : Set ι).Pairwise (Commute on f)) :
    (s.biUnion t).ten f = s.ten fun i => (t i).ten f := by
  rw [ten_of_perm hc (toList_perm_biUnion h), List.prod_map_flatMap]
  rfl
end PortAuxPortNeutralUnitary.Finset
end
end
end

-- Cat.Weave.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet} {ι κ : Type*}

def Ob.interchange [C.Tensor] (a b c d : C.Ob) : C.Arr :=
  a.id * b.swap c * d.id

structure Weave (C : Sheet) (ι : Type*) where
  obj (s : Finset ι) : C.Ob
  unit : C.Arr
  mul (s t : Finset ι) : C.Arr
namespace Weave
open scoped Classical
theorem ext {s t : C.Weave ι} (ho : ∀ i, s.obj i = t.obj i) (hu : s.unit = t.unit)
    (hm : ∀ i j, s.mul i j = t.mul i j) : s = t := by
  have h := funext ho
  have e := funext fun i => funext (hm i)
  cases s
  cases t
  congr

def group (S : C.Weave ι) (f : κ → Finset ι) : C.Weave κ where
  obj s := S.obj (s.biUnion f)
  unit := S.unit
  mul s t := S.mul (s.biUnion f) (t.biUnion f)
variable [C.Tensor]

structure Good (S : C.Weave ι) : Prop where
  unit_on : (Sheet.Arr.On S.unit 1 (S.obj ∅))
  mul_on [DecidableEq ι] (s t) : (Sheet.Arr.On (S.mul s t) (S.obj s * S.obj t) (S.obj (s ∪ t)))
  unit_iso : S.unit.Iso
  mul_iso {s t} : Disjoint s t → (S.mul s t).Iso
  comm {s t} :
    Disjoint s t → (Sheet.Arr.comp (S.mul t s) ((S.obj s).swap (S.obj t))) = S.mul s t
  unit_mul (s) : (Sheet.Arr.comp (S.mul ∅ s) (S.unit * (S.obj s).id)) = (S.obj s).id
  assoc [DecidableEq ι] {s t u} :
    Disjoint s t → Disjoint s u → Disjoint t u →
    (Sheet.Arr.comp (S.mul (s ∪ t) u) (S.mul s t * (S.obj u).id)) =
    (Sheet.Arr.comp (S.mul s (t ∪ u)) ((S.obj s).id * S.mul t u))

instance : One (C.Weave ι) :=
  ⟨⟨fun _ => 1, 1, fun _ _ => 1⟩⟩

instance : Mul (C.Weave ι) where
  mul S T :=
    { obj := fun s => S.obj s * T.obj s
      unit := S.unit * T.unit
      mul := fun s t => (Sheet.Arr.comp (S.mul s t * T.mul s t) ((S.obj s).interchange (T.obj s) (S.obj t) (T.obj t))) }

structure Hom (S T : C.Weave ι) (F : Finset ι → C.Arr) : Prop where
  typed (s) : (Sheet.Arr.On (F s) (S.obj s) (T.obj s))
  unit : (Sheet.Arr.comp (F ∅) S.unit) = T.unit
  mul [DecidableEq ι] {s t} : Disjoint s t →
    (Sheet.Arr.comp (F (s ∪ t)) (S.mul s t)) = (Sheet.Arr.comp (T.mul s t) (F s * F t))

def zip (S T : C.Weave ι) (f : ι → C.Arr) : Finset ι → C.Arr :=
  if h : ∃ F, S.Hom T F ∧
       ∀ i, ((Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i}))) → F {i} = f i then
    h.choose else fun s => (S.obj s).zero (T.obj s)
variable [C.Rectangle]

structure IsRect (S : C.Weave ι) (G : Finset ι → C.Cut) : Prop where
  le (s) : G s ≤ (S.obj s).full
  empty : G ∅ = (S.obj ∅).full
  mul [DecidableEq ι] {s t} : Disjoint s t →
    G (s ∪ t) = (S.mul s t).map (G s * G t)

def rect (S : C.Weave ι) (g : ι → C.Cut) : Finset ι → C.Cut :=
  if h : ∃ G, S.IsRect G ∧
       ∀ i, g i ≤ (S.obj {i}).full → G {i} = g i then
    h.choose else fun _ => ⊥
end Weave
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Tensor.Perm.lean
section
section
noncomputable section
open List
namespace PortAuxPortNeutralUnitary.List
open List
variable {ι κ A : Type*} [Monoid A]

def ten (l : List ι) (X : ι → A) : A := (l.map X).prod

@[simp] theorem ten_nil (X : ι → A) : ([] : List ι).ten X = 1 := rfl

@[simp] theorem ten_cons (i : ι) (l : List ι) (X : ι → A) :
    (i :: l).ten X = X i * l.ten X := by rw [ten, map_cons, prod_cons, ten]

@[simp] theorem ten_append (l m : List ι) (X : ι → A) :
    (l ++ m).ten X = l.ten X * m.ten X := by
  rw [ten, map_append, prod_append, ten, ten]

@[simp] theorem ten_map (l : List κ) (f : κ → ι) (X : ι → A) :
    (l.map f).ten X = l.ten (fun k => X (f k)) := by rw [ten, map_map]; rfl

@[simp] theorem ten_flatMap (l : List κ) (f : κ → List ι) (X : ι → A) :
    (l.flatMap f).ten X = l.ten (fun k => (f k).ten X) :=
  by induction l with
     | nil => simp
     | cons i l ih => rw [List.flatMap_cons, ten_append, ten_cons, ih]

theorem ten_congr {l : List ι} {X Y : ι → A} (h : ∀ i ∈ l, X i = Y i) :
    l.ten X = l.ten Y := by rw [ten, ten, map_congr_left h]

@[simp] theorem ten_one (l : List ι) : l.ten (fun _ => (1 : A)) = 1 := by
  induction l <;> simp [*]

end PortAuxPortNeutralUnitary.List
variable {ι κ A : Type*} [Monoid A]
@[simp] theorem PortAuxPortNeutralUnitary.Finset.ten_toList (s : Finset ι) (X : ι → A) :
    s.toList.ten X = s.ten X := rfl

theorem PortAuxPortNeutralUnitary.Finset.ten_univ_unique {ι A : Type*} [Monoid A] [Fintype ι]
    [Subsingleton ι] (X : ι → A) (i : ι) : Finset.univ.ten X = X i := by
  have h : Finset.univ = ({i} : Finset ι) := by
    ext j; simp [show j = i from Subsingleton.elim ..]
  rw [h, Finset.ten_singleton]
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Finset Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet} [C.Tensor] {ι κ ν : Type*}
namespace Arr

@[simp] theorem src_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).src = l.ten (fun i => (f i).src) := by
  induction l <;> simp [*]

@[simp] theorem tgt_list_ten (l : List ι) (f : ι → C.Arr) :
    (l.ten f).tgt = l.ten (fun i => (f i).tgt) := by
  induction l <;> simp [*]

@[simp] theorem src_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).src = s.ten (fun i => (f i).src) :=
  src_list_ten s.toList f

@[simp] theorem tgt_ten (s : Finset ι) (f : ι → C.Arr) :
    (s.ten f).tgt = s.ten (fun i => (f i).tgt) :=
  tgt_list_ten s.toList f
variable {X Y : ι → C.Ob} {f : ι → C.Arr}

theorem list_ten_on {l : List ι} (h : ∀ i ∈ l, (Sheet.Arr.On (f i) (X i) (Y i))) :
    (Sheet.Arr.On (l.ten f) (l.ten X) (l.ten Y)) :=
  ⟨(src_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).src),
   (tgt_list_ten ..).trans (List.ten_congr fun i hi => (h i hi).tgt)⟩

theorem ten_on {s : Finset ι} (h : ∀ i ∈ s, (Sheet.Arr.On (f i) (X i) (Y i))) :
    (Sheet.Arr.On (s.ten f) (s.ten X) (s.ten Y)) :=
  list_ten_on (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))
end Arr

inductive Route (X : ι → C.Ob) : List ι → List ι → C.Arr → Prop
  | id (l) : Route X l l (l.ten X).id
  | swap (l k) : Route X (l ++ k) (k ++ l) ((l.ten X).swap (k.ten X))
  | mul {l k l' k' a b} :
      Route X l l' a → Route X k k' b → Route X (l ++ k) (l' ++ k') (a*b)
  | comp {l k m a b} : Route X k m b → Route X l k a → Route X l m ((Sheet.Arr.comp b a))

def weave (X : ι → C.Ob) (l k : List ι) : C.Arr :=
  pick (l.ten X) (k.ten X) (Route X l k)

theorem weave_on (X : ι → C.Ob) (l k : List ι) :
    (Sheet.Arr.On (weave X l k) (l.ten X) (k.ten X)) :=
  pick_on ..

@[simp] theorem src_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).src = l.ten X :=
  (weave_on ..).src

@[simp] theorem tgt_weave (X : ι → C.Ob) (l k : List ι) :
    (weave X l k).tgt = k.ten X :=
  (weave_on ..).tgt
open scoped Classical

def Weave.of (X : ι → C.Ob) : C.Weave ι where
  obj s := s.ten X
  unit := 1
  mul s t := weave X (s.toList ++ t.toList) (s ∪ t).toList

@[simp] theorem Weave.of_obj (X : ι → C.Ob) (s : Finset ι) :
    (of X).obj s = s.ten X := rfl

@[simp] theorem Weave.of_unit (X : ι → C.Ob) :
    (of X).unit = 1 := rfl

theorem Weave.of_mul (X : ι → C.Ob) [DecidableEq ι] (s t : Finset ι) :
    (of X).mul s t = weave X (s.toList ++ t.toList) (s ∪ t).toList := by
  unfold of
  dsimp
  congr
  exact Subsingleton.elim _ _
namespace Ob
open Finset
open Finset
variable [Fintype ι] [Fintype κ]
variable (X : ι → C.Ob)

def reTen (e : κ ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.map e)

def splitTen [Fintype ν] (e : κ ⊕ ν ≃ ι) : C.Arr :=
  weave X univ.toList
    (univ.toList.map (fun i => e (.inl i)) ++ univ.toList.map (fun j => e (.inr j)))

def groupTen [Fintype ν] (e : κ × ν ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e (i,j))
variable {τ : κ → Type*} [∀ i, Fintype (τ i)]

def groupTen' (e : (Σ i : κ, τ i) ≃ ι) : C.Arr :=
  weave X univ.toList (univ.toList.flatMap fun i => univ.toList.map fun j => e ⟨i,j⟩)
variable [Fintype ν]

@[simp] theorem src_reTen (e : κ ≃ ι) :
    (reTen X e).src = univ.ten X := by simp [reTen]

@[simp] theorem tgt_reTen (e : κ ≃ ι) :
    (reTen X e).tgt =
      univ.ten (fun i => X (e i)) := by
  simp [reTen]

theorem reTen_on (e : κ ≃ ι) :
    (Sheet.Arr.On (reTen X e) (univ.ten X) (univ.ten (fun i => X (e i)))) := by exact on_iff.mpr ⟨src_reTen X e, tgt_reTen X e⟩

@[simp] theorem src_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).src = univ.ten X := by simp [splitTen]

@[simp] theorem tgt_splitTen (e : κ ⊕ ν ≃ ι) :
    (splitTen X e).tgt =
      univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j))) := by
  simp [splitTen]

theorem splitTen_on (e : κ ⊕ ν ≃ ι) :
    (Sheet.Arr.On (splitTen X e) (univ.ten X) (univ.ten (fun i => X (e (.inl i))) * univ.ten (fun j => X (e (.inr j))))) := by exact on_iff.mpr ⟨src_splitTen X e, tgt_splitTen X e⟩

@[simp] theorem src_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).src = univ.ten X := by simp [groupTen]

@[simp] theorem tgt_groupTen (e : κ × ν ≃ ι) :
    (groupTen X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e (i,j)))) := by
  simp [groupTen]

theorem groupTen_on (e : κ × ν ≃ ι) :
    (Sheet.Arr.On (groupTen X e) (univ.ten X) (univ.ten (fun i => univ.ten (fun j => X (e (i,j)))))) := by exact on_iff.mpr ⟨src_groupTen X e, tgt_groupTen X e⟩

@[simp] theorem src_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).src = univ.ten X := by simp [groupTen']

@[simp] theorem tgt_groupTen' (e : (Σ i : κ, τ i) ≃ ι) :
    (groupTen' X e).tgt =
      univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩))) := by
  simp [groupTen']

theorem groupTen'_on (e : (Σ i : κ, τ i) ≃ ι) :
    (Sheet.Arr.On (groupTen' X e) (univ.ten X) (univ.ten (fun i => univ.ten (fun j => X (e ⟨i,j⟩))))) := by exact on_iff.mpr ⟨src_groupTen' X e, tgt_groupTen' X e⟩
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Weave.Interchange.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr
variable {C : Sheet} [C.Tensor] (a b c d : C.Ob)

theorem interchange_on :
    (Sheet.Arr.On (interchange a b c d) ((a*b)*(c*d)) ((a*c)*(b*d))) := by
  unfold interchange
  exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (a.id * b.swap c) d.id) (Eq.trans (Eq.trans (congrArg (fun x => x * d.id.src) (Eq.trans (src_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).src) (src_id a)) (congrArg (fun x => a * x) (src_swap b c))))) (congrArg (fun x => a * (b * c) * x) (src_id d))) (Eq.trans (mul_assoc a (b * c) d) (congrArg (fun x => a * x) (mul_assoc b c d))))) (Eq.symm (mul_assoc a b (c * d))), Eq.trans (Eq.trans (tgt_mul (a.id * b.swap c) d.id) (Eq.trans (Eq.trans (congrArg (fun x => x * d.id.tgt) (Eq.trans (tgt_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).tgt) (tgt_id a)) (congrArg (fun x => a * x) (tgt_swap b c))))) (congrArg (fun x => a * (c * b) * x) (tgt_id d))) (Eq.trans (mul_assoc a (c * b) d) (congrArg (fun x => a * x) (mul_assoc c b d))))) (Eq.symm (mul_assoc a c (b * d)))⟩

@[simp] theorem src_interchange :
    (interchange a b c d).src = (a*b)*(c*d) :=
  (interchange_on ..).src

@[simp] theorem tgt_interchange :
    (interchange a b c d).tgt = (a*c)*(b*d) :=
  (interchange_on ..).tgt

@[simp] theorem iso_interchange : (interchange a b c d).Iso := by
  unfold interchange
  exact Iso.mul (Iso.mul (iso_id a) (iso_swap b c)) (iso_id d)

@[simp] theorem interchange_interchange :
    (Sheet.Arr.comp (interchange a b c d) (interchange a c b d)) = ((a*c)*(b*d)).id := by
  unfold interchange
  (focus (rewrite [← comp_mul_comp, ← comp_mul_comp, id_comp, id_comp, swap_swap, ← id_mul, ← id_mul]; rotate_left; exact tgt_id d; exact tgt_id a; exact Eq.trans (tgt_id a) (Eq.symm (src_id a)); exact Eq.trans (tgt_swap c b) (Eq.symm (src_swap b c)); exact Eq.trans (Eq.trans (tgt_mul a.id (c.swap b)) (Eq.trans (congrArg (fun x => x * (c.swap b).tgt) (tgt_id a)) (congrArg (fun x => a * x) (tgt_swap c b)))) (Eq.symm (Eq.trans (src_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).src) (src_id a)) (congrArg (fun x => a * x) (src_swap b c))))); exact Eq.trans (tgt_id d) (Eq.symm (src_id d)); try with_reducible rfl))
  simp only [mul_assoc]

@[simp] theorem inv_interchange :
    (interchange a b c d).inv = interchange a c b d :=
  (iso_interchange ..).inv_eq_of_right (by exact Eq.trans (Eq.trans (tgt_interchange a c b d) (mul_assoc a b (c * d))) (Eq.symm (Eq.trans (src_interchange a b c d) (mul_assoc a b (c * d))))) (by rw [interchange_interchange, tgt_interchange])

@[simp] theorem interchange_one_left :
    interchange a 1 c d = (a*(c*d)).id := by
  rw [interchange, swap_one_left, ← id_mul, ← id_mul, mul_assoc]

@[simp] theorem interchange_one_right :
    interchange a b 1 d = ((a*b)*d).id := by
  rw [interchange, swap_one_right, ← id_mul, ← id_mul]

theorem interchange_nat (f g h k : C.Arr) :
    (Sheet.Arr.comp (interchange f.tgt g.tgt h.tgt k.tgt) (f*g*(h*k))) =
      (Sheet.Arr.comp (f*h*(g*k)) (interchange f.src g.src h.src k.src)) := by
  unfold interchange
  (focus (rewrite [← mul_assoc (f*g), mul_assoc f g, ← comp_mul_comp, ← comp_mul_comp, id_comp, id_comp,
    swap_nat, ← mul_assoc (f*h), mul_assoc f h]; rotate_left; exact Eq.refl k.tgt; exact Eq.refl f.tgt; exact Eq.symm (src_id f.tgt); exact Eq.trans (tgt_mul g h) (Eq.symm (src_swap g.tgt h.tgt)); exact Eq.trans (Eq.trans (tgt_mul f (g * h)) (congrArg (fun x => f.tgt * x) (tgt_mul g h))) (Eq.symm (Eq.trans (src_mul f.tgt.id (g.tgt.swap h.tgt)) (Eq.trans (congrArg (fun x => x * (g.tgt.swap h.tgt).src) (src_id f.tgt)) (congrArg (fun x => f.tgt * x) (src_swap g.tgt h.tgt))))); exact Eq.symm (src_id k.tgt); try with_reducible rfl))
  symm
  (focus (rewrite [← comp_mul_comp, ← comp_mul_comp, comp_id, comp_id]; rotate_left; exact Eq.refl k.src; exact Eq.refl f.src; exact tgt_id f.src; exact Eq.trans (tgt_swap g.src h.src) (Eq.symm (src_mul h g)); exact Eq.trans (Eq.trans (tgt_mul f.src.id (g.src.swap h.src)) (Eq.trans (congrArg (fun x => x * (g.src.swap h.src).tgt) (tgt_id f.src)) (congrArg (fun x => f.src * x) (tgt_swap g.src h.src)))) (Eq.symm (Eq.trans (src_mul f (h * g)) (congrArg (fun x => f.src * x) (src_mul h g)))); exact tgt_id k.src; try with_reducible rfl))

theorem interchange_nat_on {a b c d a' b' c' d' : C.Ob} {f g h k : C.Arr}
    (hf : (Sheet.Arr.On f a a')) (hg : (Sheet.Arr.On g b b')) (hh : (Sheet.Arr.On h c c')) (hk : (Sheet.Arr.On k d d')) :
    (Sheet.Arr.comp (interchange a' b' c' d') (f*g*(h*k))) =
      (Sheet.Arr.comp (f*h*(g*k)) (interchange a b c d)) := by
  rw [← hf.tgt, ← hg.tgt, ← hh.tgt, ← hk.tgt, interchange_nat, hf.src, hg.src, hh.src, hk.src]

theorem interchange_swap_rows :
    (Sheet.Arr.comp (interchange c d a b) ((a*b).swap (c*d))) =
      (Sheet.Arr.comp (a.swap c * b.swap d) (interchange a b c d)) := by
  have block : (a*b).swap (c*d) =
      (Sheet.Arr.comp (interchange c a d b) ((Sheet.Arr.comp (a.swap c * b.swap d) (interchange a b c d)))) := by
    rw [swap_mul_left, swap_mul_right, swap_mul_right]
    (focus (rewrite [comp_mul_id, id_mul_comp, comp_assoc]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (b.swap c) d.id) (Eq.trans (Eq.trans (congrArg (fun x => x * d.id.tgt) (tgt_swap b c)) (congrArg (fun x => c * b * x) (tgt_id d))) (mul_assoc c b d))) (Eq.symm (Eq.trans (src_mul c.id (b.swap d)) (Eq.trans (congrArg (fun x => x * (b.swap d).src) (src_id c)) (congrArg (fun x => c * x) (src_swap b d))))); exact Eq.trans (Eq.trans (tgt_mul (a.swap c) d.id) (Eq.trans (Eq.trans (congrArg (fun x => x * d.id.tgt) (tgt_swap a c)) (congrArg (fun x => c * a * x) (tgt_id d))) (mul_assoc c a d))) (Eq.symm (Eq.trans (src_mul c.id (a.swap d)) (Eq.trans (congrArg (fun x => x * (a.swap d).src) (src_id c)) (congrArg (fun x => c * x) (src_swap a d))))); try with_reducible rfl))
    unfold interchange
    rw [mul_assoc a.id (b.swap c), ← comp_assoc (a.swap c * d.id * b.id)]
    rw [mul_assoc (a.swap c), ← id_mul, ← mul_assoc a.id c.id, ← id_mul]
    (focus (rewrite [← comp_mul_comp, id_comp, comp_id]; rotate_left; exact src_swap a c; exact tgt_swap b d; exact Eq.trans (tgt_id (a * c)) (Eq.symm (src_swap a c)); exact Eq.trans (tgt_swap b d) (Eq.symm (src_id (d * b))); try with_reducible rfl))
  (focus (rewrite [block, ← comp_assoc, interchange_interchange, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_comp (a.swap c * b.swap d) (interchange a b c d)) (Eq.trans (tgt_mul (a.swap c) (b.swap d)) (Eq.trans (Eq.trans (congrArg (fun x => x * (b.swap d).tgt) (tgt_swap a c)) (congrArg (fun x => c * a * x) (tgt_swap b d))) (mul_assoc c a (d * b))))) (Eq.symm (mul_assoc c a (d * b))); try with_reducible rfl))

theorem interchange_swap_cols :
    (Sheet.Arr.comp ((a*c).swap (b*d)) (interchange a b c d)) =
      (Sheet.Arr.comp (interchange b a d c) (a.swap b * c.swap d)) := by
  apply (iso_interchange b d a c).mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp ((a * c).swap (b * d)) (interchange a b c d)) (Eq.trans (tgt_swap (a * c) (b * d)) (mul_assoc b d (a * c)))) (Eq.symm (Eq.trans (src_interchange b d a c) (mul_assoc b d (a * c))))) (by exact Eq.trans (Eq.trans (tgt_comp (interchange b a d c) (a.swap b * c.swap d)) (Eq.trans (tgt_interchange b a d c) (mul_assoc b d (a * c)))) (Eq.symm (Eq.trans (src_interchange b d a c) (mul_assoc b d (a * c)))))
  (focus (rewrite [← comp_assoc, interchange_swap_rows, comp_assoc, interchange_interchange, comp_id,
    ← comp_assoc, interchange_interchange, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (a.swap b) (c.swap d)) (Eq.trans (Eq.trans (congrArg (fun x => x * (c.swap d).tgt) (tgt_swap a b)) (congrArg (fun x => b * a * x) (tgt_swap c d))) (mul_assoc b a (d * c)))) (Eq.symm (mul_assoc b a (d * c))); exact Eq.trans (Eq.trans (src_mul (a.swap b) (c.swap d)) (Eq.trans (Eq.trans (congrArg (fun x => x * (c.swap d).src) (src_swap a b)) (congrArg (fun x => a * b * x) (src_swap c d))) (mul_assoc a b (c * d)))) (Eq.symm (mul_assoc a b (c * d))); try with_reducible rfl))

theorem interchange_three_rows (e f : C.Ob) :
    (Sheet.Arr.comp (interchange (a*c) (b*d) e f) (interchange a b c d * (e*f).id)) =
    (Sheet.Arr.comp (interchange a b (c*e) (d*f)) ((a*b).id * interchange c d e f)) := by
  let k := interchange (a*c) b e (d*f)
  have l : interchange (a*c) (b*d) e f =
      (Sheet.Arr.comp k ((a*(c*b)).id * (d.swap e * f.id))) := by
    rw [interchange, swap_mul_left]
    (focus (rewrite [id_mul_comp, comp_mul_id]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (a * c).id (b.id * d.swap e)) (Eq.trans (Eq.trans (congrArg (fun x => x * (b.id * d.swap e).tgt) (tgt_id (a * c))) (congrArg (fun x => a * c * x) (Eq.trans (tgt_mul b.id (d.swap e)) (Eq.trans (congrArg (fun x => x * (d.swap e).tgt) (tgt_id b)) (congrArg (fun x => b * x) (tgt_swap d e)))))) (mul_assoc a c (b * (e * d))))) (Eq.symm (Eq.trans (src_mul (a * c).id (b.swap e * d.id)) (Eq.trans (Eq.trans (congrArg (fun x => x * (b.swap e * d.id).src) (src_id (a * c))) (congrArg (fun x => a * c * x) (Eq.trans (src_mul (b.swap e) d.id) (Eq.trans (Eq.trans (congrArg (fun x => x * d.id.src) (src_swap b e)) (congrArg (fun x => b * e * x) (src_id d))) (mul_assoc b e d))))) (mul_assoc a c (b * (e * d)))))); exact Eq.trans (Eq.trans (tgt_mul b.id (d.swap e)) (Eq.trans (congrArg (fun x => x * (d.swap e).tgt) (tgt_id b)) (congrArg (fun x => b * x) (tgt_swap d e)))) (Eq.symm (Eq.trans (src_mul (b.swap e) d.id) (Eq.trans (Eq.trans (congrArg (fun x => x * d.id.src) (src_swap b e)) (congrArg (fun x => b * e * x) (src_id d))) (mul_assoc b e d)))); try with_reducible rfl))
    unfold k interchange
    simp only [id_mul, mul_assoc]
  have r : interchange a b (c*e) (d*f) =
      (Sheet.Arr.comp k ((a.id * b.swap c) * (e*(d*f)).id)) := by
    rw [interchange, swap_mul_right]
    (focus (rewrite [id_mul_comp, comp_mul_id]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul a.id (b.swap c * e.id)) (Eq.trans (congrArg (fun x => x * (b.swap c * e.id).tgt) (tgt_id a)) (congrArg (fun x => a * x) (Eq.trans (tgt_mul (b.swap c) e.id) (Eq.trans (Eq.trans (congrArg (fun x => x * e.id.tgt) (tgt_swap b c)) (congrArg (fun x => c * b * x) (tgt_id e))) (mul_assoc c b e)))))) (Eq.symm (Eq.trans (src_mul a.id (c.id * b.swap e)) (Eq.trans (congrArg (fun x => x * (c.id * b.swap e).src) (src_id a)) (congrArg (fun x => a * x) (Eq.trans (src_mul c.id (b.swap e)) (Eq.trans (congrArg (fun x => x * (b.swap e).src) (src_id c)) (congrArg (fun x => c * x) (src_swap b e)))))))); exact Eq.trans (Eq.trans (tgt_mul (b.swap c) e.id) (Eq.trans (Eq.trans (congrArg (fun x => x * e.id.tgt) (tgt_swap b c)) (congrArg (fun x => c * b * x) (tgt_id e))) (mul_assoc c b e))) (Eq.symm (Eq.trans (src_mul c.id (b.swap e)) (Eq.trans (congrArg (fun x => x * (b.swap e).src) (src_id c)) (congrArg (fun x => c * x) (src_swap b e))))); try with_reducible rfl))
    unfold k interchange
    simp only [id_mul, mul_assoc]
  rw [l, r, interchange, interchange]
  rw [mul_assoc (a.id * b.swap c), ← id_mul, mul_assoc c.id,
    ← mul_assoc (a*b).id, ← id_mul]
  (focus (rewrite [comp_assoc, ← comp_mul_comp, id_comp, comp_id, comp_assoc, ← comp_mul_comp, id_comp,
    comp_id]; rotate_left; exact Eq.trans (Eq.trans (src_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).src) (src_id a)) (congrArg (fun x => a * x) (src_swap b c)))) (Eq.symm (mul_assoc a b c)); exact Eq.trans (tgt_mul (d.swap e) f.id) (Eq.trans (Eq.trans (congrArg (fun x => x * f.id.tgt) (tgt_swap d e)) (congrArg (fun x => e * d * x) (tgt_id f))) (mul_assoc e d f)); exact Eq.trans (Eq.trans (tgt_id (a * b * c)) (mul_assoc a b c)) (Eq.symm (Eq.trans (src_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).src) (src_id a)) (congrArg (fun x => a * x) (src_swap b c))))); exact Eq.trans (Eq.trans (tgt_mul (d.swap e) f.id) (Eq.trans (Eq.trans (congrArg (fun x => x * f.id.tgt) (tgt_swap d e)) (congrArg (fun x => e * d * x) (tgt_id f))) (mul_assoc e d f))) (Eq.symm (src_id (e * (d * f)))); exact Eq.trans (src_mul (d.swap e) f.id) (Eq.trans (Eq.trans (congrArg (fun x => x * f.id.src) (src_swap d e)) (congrArg (fun x => d * e * x) (src_id f))) (mul_assoc d e f)); exact Eq.trans (tgt_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).tgt) (tgt_id a)) (congrArg (fun x => a * x) (tgt_swap b c))); exact Eq.trans (Eq.trans (tgt_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).tgt) (tgt_id a)) (congrArg (fun x => a * x) (tgt_swap b c)))) (Eq.symm (src_id (a * (c * b)))); exact Eq.trans (tgt_id (d * (e * f))) (Eq.symm (Eq.trans (src_mul (d.swap e) f.id) (Eq.trans (Eq.trans (congrArg (fun x => x * f.id.src) (src_swap d e)) (congrArg (fun x => d * e * x) (src_id f))) (mul_assoc d e f)))); try with_reducible rfl))

theorem interchange_three_cols (e f : C.Ob) :
    (Sheet.Arr.comp (interchange a b d e * (c*f).id) (interchange (a*b) c (d*e) f)) =
    (Sheet.Arr.comp ((a*d).id * interchange b c e f) (interchange a (b*c) d (e*f))) := by
  have h := congrArg Arr.inv (interchange_three_rows a d b e c f)
  have iid (x : C.Ob) : x.id.inv = x.id :=
    (iso_id x).inv_eq_of_right (by exact Eq.trans (tgt_id x) (Eq.symm (src_id x))) (by (focus (rewrite [id_comp]; rotate_left; exact tgt_id x; try with_reducible rfl)); rfl)
  (focus (rewrite [inv_comp_eq, inv_comp_eq, Iso.inv_mul, Iso.inv_mul] at h; rotate_left; exact iso_id (a * d); exact iso_interchange b e c f; exact iso_interchange a d b e; exact iso_id (c * f); exact iso_interchange a d (b * c) (e * f); exact Iso.mul (iso_id (a * d)) (iso_interchange b e c f); exact Eq.trans (Eq.trans (tgt_mul (a * d).id (interchange b e c f)) (Eq.trans (Eq.trans (congrArg (fun x => x * (interchange b e c f).tgt) (tgt_id (a * d))) (congrArg (fun x => a * d * x) (Eq.trans (tgt_interchange b e c f) (mul_assoc b c (e * f))))) (mul_assoc a d (b * (c * (e * f)))))) (Eq.symm (Eq.trans (src_interchange a d (b * c) (e * f)) (Eq.trans (mul_assoc a d (b * c * (e * f))) (congrArg (fun x => a * (d * x)) (mul_assoc b c (e * f)))))); exact iso_interchange (a * b) (d * e) c f; exact Iso.mul (iso_interchange a d b e) (iso_id (c * f)); exact Eq.trans (Eq.trans (tgt_mul (interchange a d b e) (c * f).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (c * f).id.tgt) (Eq.trans (tgt_interchange a d b e) (mul_assoc a b (d * e)))) (congrArg (fun x => a * (b * (d * e)) * x) (tgt_id (c * f)))) (Eq.trans (mul_assoc a (b * (d * e)) (c * f)) (congrArg (fun x => a * x) (Eq.trans (mul_assoc b (d * e) (c * f)) (congrArg (fun x => b * x) (mul_assoc d e (c * f)))))))) (Eq.symm (Eq.trans (src_interchange (a * b) (d * e) c f) (Eq.trans (mul_assoc (a * b) (d * e) (c * f)) (Eq.trans (mul_assoc a b (d * e * (c * f))) (congrArg (fun x => a * (b * x)) (mul_assoc d e (c * f))))))); try with_reducible rfl))
  simp only [inv_interchange, iid] at h
  exact h
section
variable [C.Rectangle]
variable {a b c d : C.Ob} {U V W Z : C.Cut}

theorem map_interchange
    (hu : U ≤ a.full) (hv : V ≤ b.full) (hw : W ≤ c.full) (hz : Z ≤ d.full) :
    (interchange a b c d).map (U*V*(W*Z)) = U*W*(V*Z) := by
  (focus (rewrite [interchange, ← mul_assoc (U*V), mul_assoc U, map_mul_id, map_id_mul,
    map_swap_mul hv hw]; rotate_left; exact hu; exact Eq.mpr (congrArg (fun x => V * W ≤ x.full) (src_swap b c)) (Cut.mul_le_full hv hw); exact Eq.mpr (congrArg (fun x => U * (V * W) ≤ x.full) (Eq.trans (src_mul a.id (b.swap c)) (Eq.trans (congrArg (fun x => x * (b.swap c).src) (src_id a)) (congrArg (fun x => a * x) (src_swap b c))))) (Cut.mul_le_full hu (Cut.mul_le_full hv hw)); exact hz; try with_reducible rfl))
  simp only [mul_assoc]

theorem comap_interchange
    (hu : U ≤ a.full) (hv : V ≤ b.full) (hw : W ≤ c.full) (hz : Z ≤ d.full) :
    (interchange a b c d).comap (U*W*(V*Z)) = U*V*(W*Z) := by
  rw [← (iso_interchange ..).map_inv, inv_interchange, map_interchange hu hw hv hz]
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end

-- Cat.Tensor.Unzip.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut
variable {C : Sheet} [C.Tensor] {ι : Type*}

def unzipWord : List ι → (ι → C.Ob) → (ι → C.Ob) → C.Arr
  | [], _, _ => 1
  | i :: l, X, Y =>
    (Sheet.Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y)) ((X i * Y i).id * unzipWord l X Y))

def unzipTen (s : Finset ι) (X Y : ι → C.Ob) : C.Arr :=
  unzipWord s.toList X Y
variable (i : ι) (l : List ι) (s : Finset ι) (X Y Z : ι → C.Ob)

@[simp] theorem unzipWord_nil : unzipWord [] X Y = 1 := unzipWord.eq_1 ..

theorem unzipWord_cons : unzipWord (i :: l) X Y =
    (Sheet.Arr.comp (interchange (X i) (Y i) (l.ten X) (l.ten Y)) ((X i * Y i).id * unzipWord l X Y)) :=
  unzipWord.eq_2 ..

@[simp] theorem unzipWord_singleton : unzipWord [i] X Y = (X i * Y i).id := by
  (focus (rewrite [unzipWord_cons, unzipWord_nil, mul_one, List.ten_nil, List.ten_nil,
    interchange_one_right, mul_one, comp_id]; rotate_left; exact src_id (X i * Y i); try with_reducible rfl))

@[simp] theorem unzipWord_toList : unzipWord s.toList X Y = unzipTen s X Y := rfl

@[simp] theorem unzipTen_empty : unzipTen ∅ X Y = 1 := by simp [unzipTen]

@[simp] theorem unzipTen_singleton : unzipTen {i} X Y = (X i * Y i).id := by simp [unzipTen]

theorem unzipWord_on :
    (Sheet.Arr.On (unzipWord l X Y) (l.ten (fun i => X i * Y i)) (l.ten X * l.ten Y)) := by
  induction l with
  | nil => rw [unzipWord_nil]; exact on_iff.mpr ⟨Eq.trans src_one (Eq.symm (List.ten_nil fun i => X i * Y i)), Eq.trans tgt_one (Eq.symm (Eq.trans (Eq.trans (congrArg (fun x => x * List.ten [] Y) (List.ten_nil X)) (congrArg (fun x => 1 * x) (List.ten_nil Y))) (mul_one 1)))⟩
  | cons i l ih => rw [unzipWord_cons]; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (interchange (X i) (Y i) (List.ten l X) (List.ten l Y)) ((X i * Y i).id * unzipWord l X Y)) (Eq.trans (src_mul (X i * Y i).id (unzipWord l X Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (unzipWord l X Y).src) (src_id (X i * Y i))) (congrArg (fun x => X i * Y i * x) (on_iff.mp ih).left)) (mul_assoc (X i) (Y i) (List.ten l fun i => X i * Y i))))) (Eq.symm (Eq.trans (List.ten_cons i l fun i => X i * Y i) (mul_assoc (X i) (Y i) (List.ten l fun i => X i * Y i)))), Eq.trans (Eq.trans (tgt_comp (interchange (X i) (Y i) (List.ten l X) (List.ten l Y)) ((X i * Y i).id * unzipWord l X Y)) (Eq.trans (tgt_interchange (X i) (Y i) (List.ten l X) (List.ten l Y)) (mul_assoc (X i) (List.ten l X) (Y i * List.ten l Y)))) (Eq.symm (Eq.trans (Eq.trans (congrArg (fun x => x * List.ten (i :: l) Y) (List.ten_cons i l X)) (congrArg (fun x => X i * List.ten l X * x) (List.ten_cons i l Y))) (mul_assoc (X i) (List.ten l X) (Y i * List.ten l Y))))⟩

@[simp] theorem src_unzipWord :
    (unzipWord l X Y).src = l.ten (fun i => X i * Y i) :=
  (unzipWord_on ..).src

@[simp] theorem tgt_unzipWord :
    (unzipWord l X Y).tgt = l.ten X * l.ten Y :=
  (unzipWord_on ..).tgt

@[simp] theorem iso_unzipWord : (unzipWord l X Y).Iso := by
  induction l with
  | nil => rw [unzipWord_nil]; exact iso_one
  | cons i l ih => rw [unzipWord_cons]; exact Iso.comp (iso_interchange (X i) (Y i) (List.ten l X) (List.ten l Y)) (Iso.mul (iso_id (X i * Y i)) ih) (Eq.trans (Eq.trans (tgt_mul (X i * Y i).id (unzipWord l X Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (unzipWord l X Y).tgt) (tgt_id (X i * Y i))) (congrArg (fun x => X i * Y i * x) (tgt_unzipWord l X Y))) (mul_assoc (X i) (Y i) (List.ten l X * List.ten l Y)))) (Eq.symm (Eq.trans (src_interchange (X i) (Y i) (List.ten l X) (List.ten l Y)) (mul_assoc (X i) (Y i) (List.ten l X * List.ten l Y)))))

theorem unzipTen_on :
    (Sheet.Arr.On (unzipTen s X Y) (s.ten (fun i => X i * Y i)) (s.ten X * s.ten Y)) :=
  unzipWord_on ..

@[simp] theorem src_unzipTen :
    (unzipTen s X Y).src = s.ten (fun i => X i * Y i) :=
  (unzipTen_on ..).src

@[simp] theorem tgt_unzipTen :
    (unzipTen s X Y).tgt = s.ten X * s.ten Y :=
  (unzipTen_on ..).tgt

@[simp] theorem iso_unzipTen : (unzipTen s X Y).Iso :=
  iso_unzipWord ..

theorem unzipWord_append (k : List ι) :
    unzipWord (l ++ k) X Y =
      (Sheet.Arr.comp (interchange (l.ten X) (l.ten Y) (k.ten X) (k.ten Y)) (unzipWord l X Y * unzipWord k X Y)) := by
  induction l with
  | nil =>
    (focus (rewrite [List.nil_append, unzipWord_nil, List.ten_nil, List.ten_nil,
      interchange_one_left, one_mul, one_mul, id_comp]; rotate_left; exact tgt_unzipWord k X Y; try with_reducible rfl))
  | cons i l ih =>
    rw [List.cons_append, unzipWord_cons, ih, unzipWord_cons]
    simp only [List.ten_append, List.ten_cons]
    (focus (rewrite [id_mul_comp, ← comp_assoc, ← interchange_three_rows, ← mul_assoc, comp_assoc,
      ← comp_mul_comp, id_comp]; rotate_left; exact tgt_unzipWord k X Y; exact Eq.trans (Eq.trans (tgt_mul (X i * Y i).id (unzipWord l X Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (unzipWord l X Y).tgt) (tgt_id (X i * Y i))) (congrArg (fun x => X i * Y i * x) (tgt_unzipWord l X Y))) (mul_assoc (X i) (Y i) (List.ten l X * List.ten l Y)))) (Eq.symm (Eq.trans (src_interchange (X i) (Y i) (List.ten l X) (List.ten l Y)) (mul_assoc (X i) (Y i) (List.ten l X * List.ten l Y)))); exact Eq.trans (tgt_unzipWord k X Y) (Eq.symm (src_id (List.ten k X * List.ten k Y))); exact Eq.trans (Eq.trans (tgt_mul (unzipWord l X Y) (unzipWord k X Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (unzipWord k X Y).tgt) (tgt_unzipWord l X Y)) (congrArg (fun x => List.ten l X * List.ten l Y * x) (tgt_unzipWord k X Y))) (mul_assoc (List.ten l X) (List.ten l Y) (List.ten k X * List.ten k Y)))) (Eq.symm (Eq.trans (src_interchange (List.ten l X) (List.ten l Y) (List.ten k X) (List.ten k Y)) (mul_assoc (List.ten l X) (List.ten l Y) (List.ten k X * List.ten k Y)))); try with_reducible rfl))

@[simp] theorem unzipWord_one_right :
    unzipWord l X (fun _ => 1) = (l.ten X).id := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    (focus (rewrite [unzipWord_cons, ih, interchange_one_left, List.ten_one,
      mul_one, mul_one, id_comp, List.ten_cons, id_mul]; rotate_left; exact Eq.trans (tgt_mul (X i).id (List.ten l X).id) (Eq.trans (congrArg (fun x => x * (List.ten l X).id.tgt) (tgt_id (X i))) (congrArg (fun x => X i * x) (tgt_id (List.ten l X)))); try with_reducible rfl))

@[simp] theorem unzipWord_one_left :
    unzipWord l (fun _ => 1) X = (l.ten X).id := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    (focus (rewrite [unzipWord_cons, ih, List.ten_one, interchange_one_right,
      one_mul, id_comp, List.ten_cons, id_mul]; rotate_left; exact Eq.trans (tgt_mul (X i).id (List.ten l X).id) (Eq.trans (congrArg (fun x => x * (List.ten l X).id.tgt) (tgt_id (X i))) (congrArg (fun x => X i * x) (tgt_id (List.ten l X)))); try with_reducible rfl))

@[simp] theorem unzipTen_one_right :
    unzipTen s X (fun _ => 1) = (s.ten X).id :=
  unzipWord_one_right ..

@[simp] theorem unzipTen_one_left :
    unzipTen s (fun _ => 1) X = (s.ten X).id :=
  unzipWord_one_left ..

theorem unzipWord_swap :
    (Sheet.Arr.comp ((l.ten X).swap (l.ten Y)) (unzipWord l X Y)) =
      (Sheet.Arr.comp (unzipWord l Y X) (l.ten (fun i => (X i).swap (Y i)))) := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    rw [unzipWord_cons, unzipWord_cons]
    simp only [List.ten_cons]
    rw [← comp_assoc, interchange_swap_cols, comp_assoc, ← comp_mul_comp, comp_id,
      ih, comp_assoc, ← comp_mul_comp, id_comp] <;> simp

theorem unzipTen_swap :
    (Sheet.Arr.comp ((s.ten X).swap (s.ten Y)) (unzipTen s X Y)) =
      (Sheet.Arr.comp (unzipTen s Y X) (s.ten (fun i => (X i).swap (Y i)))) :=
  unzipWord_swap ..

theorem unzipWord_nat (f g : ι → C.Arr) :
    (Sheet.Arr.comp (unzipWord l (fun i => (f i).tgt) (fun i => (g i).tgt)) (l.ten (fun i => f i * g i))) =
      (Sheet.Arr.comp (l.ten f * l.ten g) (unzipWord l (fun i => (f i).src) (fun i => (g i).src))) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [unzipWord_cons, unzipWord_cons]
    simp only [List.ten_cons]
    rw [comp_assoc, ← comp_mul_comp, id_comp, ih, ← comp_assoc]
    all_goals try solve | simp
    have h := interchange_nat (f i) (g i) (l.ten f) (l.ten g)
    simp only [src_list_ten, tgt_list_ten] at h
    (focus (rewrite [← h, comp_assoc, ← comp_mul_comp, comp_id]; rotate_left; exact src_mul (f i) (g i); exact Eq.trans (tgt_id ((f i).src * (g i).src)) (Eq.symm (src_mul (f i) (g i))); exact Eq.trans (tgt_unzipWord l (fun i => (f i).src) fun i => (g i).src) (Eq.symm (Eq.trans (src_mul (List.ten l f) (List.ten l g)) (Eq.trans (congrArg (fun x => x * (List.ten l g).src) (src_list_ten l f)) (congrArg (fun x => (List.ten l fun i => (f i).src) * x) (src_list_ten l g))))); try with_reducible rfl))

variable {X Y} in
theorem unzipWord_congr {l : List ι} {X' Y' : ι → C.Ob}
    (hx : ∀ i ∈ l, X i = X' i) (hy : ∀ i ∈ l, Y i = Y' i) :
    unzipWord l X Y = unzipWord l X' Y' := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hx hy
    rw [unzipWord_cons, unzipWord_cons, hx.1, hy.1, ih hx.2 hy.2,
      List.ten_congr hx.2, List.ten_congr hy.2]

variable {X Y} in
theorem unzipTen_congr {s : Finset ι} {X' Y' : ι → C.Ob}
    (hx : ∀ i ∈ s, X i = X' i) (hy : ∀ i ∈ s, Y i = Y' i) :
    unzipTen s X Y = unzipTen s X' Y' :=
  unzipWord_congr (l := s.toList) (by simpa using hx) (by simpa using hy)

variable {X Y} in
theorem unzipWord_nat_on {l : List ι} {X' Y' : ι → C.Ob} {f g : ι → C.Arr}
    (hf : ∀ i ∈ l, (Sheet.Arr.On (f i) (X i) (X' i))) (hg : ∀ i ∈ l, (Sheet.Arr.On (g i) (Y i) (Y' i))) :
    (Sheet.Arr.comp (unzipWord l X' Y') (l.ten (fun i => f i * g i))) =
      (Sheet.Arr.comp (l.ten f * l.ten g) (unzipWord l X Y)) := by
  have h := unzipWord_nat l f g
  rwa [unzipWord_congr (fun i hi => (hf i hi).src) (fun i hi => (hg i hi).src),
      unzipWord_congr (fun i hi => (hf i hi).tgt) (fun i hi => (hg i hi).tgt)] at h

theorem unzipTen_nat (f g : ι → C.Arr) :
    (Sheet.Arr.comp (unzipTen s (fun i => (f i).tgt) (fun i => (g i).tgt)) (s.ten (fun i => f i * g i))) =
      (Sheet.Arr.comp (s.ten f * s.ten g) (unzipTen s (fun i => (f i).src) (fun i => (g i).src))) :=
  unzipWord_nat ..

variable {X Y} in
theorem unzipTen_nat_on {s : Finset ι} {X' Y' : ι → C.Ob} {f g : ι → C.Arr}
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (X i) (X' i))) (hg : ∀ i ∈ s, (Sheet.Arr.On (g i) (Y i) (Y' i))) :
    (Sheet.Arr.comp (unzipTen s X' Y') (s.ten (fun i => f i * g i))) =
      (Sheet.Arr.comp (s.ten f * s.ten g) (unzipTen s X Y)) :=
  unzipWord_nat_on (l := s.toList) (by simpa using hf) (by simpa using hg)

@[simp] theorem unzipWord_map {κ : Type*} (l : List κ) (f : κ → ι) :
    unzipWord (l.map f) X Y = unzipWord l (fun j => X (f j)) (fun j => Y (f j)) := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, unzipWord_cons, unzipWord_cons, ih,
      List.ten_map, List.ten_map]

theorem unzipWord_flatMap {κ : Type*} (l : List κ) (f : κ → List ι) :
    unzipWord (l.flatMap f) X Y =
      (Sheet.Arr.comp (unzipWord l (fun j => (f j).ten X) (fun j => (f j).ten Y)) (l.ten (fun j => unzipWord (f j) X Y))) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, unzipWord_append, ih, unzipWord_cons, List.ten_flatMap,
      List.ten_flatMap, List.ten_cons, comp_assoc, ← comp_mul_comp, id_comp] <;> simp

theorem unzipWord_assoc :
    (Sheet.Arr.comp (unzipWord l X Y * (l.ten Z).id) (unzipWord l (fun i => X i * Y i) Z)) =
      (Sheet.Arr.comp ((l.ten X).id * unzipWord l Y Z) (unzipWord l X (fun i => Y i * Z i))) := by
  induction l with
  | nil => simp [id_one]
  | cons i l ih =>
    simp only [unzipWord_cons, List.ten_cons]
    have h₁ := interchange_nat (X i * Y i).id (Z i).id (unzipWord l X Y) (l.ten Z).id
    have h₂ := interchange_nat (X i).id (Y i * Z i).id (l.ten X).id (unzipWord l Y Z)
    simp only [src_id, tgt_id, src_unzipWord, tgt_unzipWord, ← id_mul] at h₁ h₂
    (focus (rewrite [comp_mul_id, id_mul_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (Y i * Z i).id (unzipWord l Y Z)) (Eq.trans (Eq.trans (congrArg (fun x => x * (unzipWord l Y Z).tgt) (tgt_id (Y i * Z i))) (congrArg (fun x => Y i * Z i * x) (tgt_unzipWord l Y Z))) (mul_assoc (Y i) (Z i) (List.ten l Y * List.ten l Z)))) (Eq.symm (Eq.trans (src_interchange (Y i) (Z i) (List.ten l Y) (List.ten l Z)) (mul_assoc (Y i) (Z i) (List.ten l Y * List.ten l Z)))); exact Eq.trans (Eq.trans (tgt_mul (X i * Y i).id (unzipWord l X Y)) (Eq.trans (Eq.trans (congrArg (fun x => x * (unzipWord l X Y).tgt) (tgt_id (X i * Y i))) (congrArg (fun x => X i * Y i * x) (tgt_unzipWord l X Y))) (mul_assoc (X i) (Y i) (List.ten l X * List.ten l Y)))) (Eq.symm (Eq.trans (src_interchange (X i) (Y i) (List.ten l X) (List.ten l Y)) (mul_assoc (X i) (Y i) (List.ten l X * List.ten l Y)))); try with_reducible rfl))
    simp only [comp_assoc]
    rw [← comp_assoc ((X i * Y i).id * _ * _), ← h₁, comp_assoc,
      ← comp_assoc ((X i * l.ten X).id * ((Y i * Z i).id * _)), ← h₂, comp_assoc]
    rw [← comp_assoc, interchange_three_cols, comp_assoc]
    (focus (rewrite [← id_mul_comp, ← id_mul_comp, ih, mul_assoc (X i)]; rotate_left; exact Eq.trans (tgt_unzipWord l X fun i => Y i * Z i) (Eq.symm (Eq.trans (src_mul (List.ten l X).id (unzipWord l Y Z)) (Eq.trans (congrArg (fun x => x * (unzipWord l Y Z).src) (src_id (List.ten l X))) (congrArg (fun x => List.ten l X * x) (src_unzipWord l Y Z))))); exact Eq.trans (tgt_unzipWord l (fun i => X i * Y i) Z) (Eq.symm (Eq.trans (src_mul (unzipWord l X Y) (List.ten l Z).id) (Eq.trans (congrArg (fun x => x * (List.ten l Z).id.src) (src_unzipWord l X Y)) (congrArg (fun x => (List.ten l fun i => X i * Y i) * x) (src_id (List.ten l Z)))))); try with_reducible rfl))

theorem unzipTen_assoc :
    (Sheet.Arr.comp (unzipTen s X Y * (s.ten Z).id) (unzipTen s (fun i => X i * Y i) Z)) =
      (Sheet.Arr.comp ((s.ten X).id * unzipTen s Y Z) (unzipTen s X (fun i => Y i * Z i))) :=
  unzipWord_assoc ..
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Cut Ob
variable {C : Sheet} [C.Tensor] [C.Rectangle] {ι : Type*}
variable {l : List ι} {s : Finset ι} {X Y : ι → C.Ob} {U V : ι → C.Cut}

theorem Cut.list_ten_le_full (h : ∀ i ∈ l, U i ≤ (X i).full) :
    l.ten U ≤ (l.ten X).full := by
  induction l with
  | nil => exact Eq.mpr (Eq.trans (congrArg (fun x => x ≤ (List.ten [] X).full) (List.ten_nil U)) (congrArg (fun x => 1 ≤ x.full) (List.ten_nil X))) one_le_full
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons]
    exact mul_le_full h.1 (ih h.2)

theorem Cut.ten_le_full (h : ∀ i ∈ s, U i ≤ (X i).full) :
    s.ten U ≤ (s.ten X).full :=
  list_ten_le_full (l := s.toList) (by simpa using h)
namespace Ob

theorem map_unzipWord (hu : ∀ i ∈ l, U i ≤ (X i).full) (hv : ∀ i ∈ l, V i ≤ (Y i).full) :
    (unzipWord l X Y).map (l.ten fun i => U i * V i) = l.ten U * l.ten V := by
  induction l with
  | nil =>
    rw [unzipWord_nil, ← id_one, map_id, inf_of_le_left (by exact Eq.mpr (congrArg (fun x => x ≤ full 1) (List.ten_nil fun i => U i * V i)) one_le_full)]
    simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at hu hv
    rw [unzipWord_cons]
    simp only [List.ten_cons]
    rw [map_comp, map_id_mul (mul_le_full hu.1 hv.1), ih hu.2 hv.2,
      map_interchange hu.1 hv.1 (list_ten_le_full hu.2) (list_ten_le_full hv.2)]
    rw [src_unzipWord]
    exact list_ten_le_full (fun i hi => mul_le_full (hu.2 i hi) (hv.2 i hi))

theorem comap_unzipWord (hu : ∀ i ∈ l, U i ≤ (X i).full) (hv : ∀ i ∈ l, V i ≤ (Y i).full) :
    (unzipWord l X Y).comap (l.ten U * l.ten V) = l.ten fun i => U i * V i := by
  rw [← map_unzipWord hu hv, (iso_unzipWord ..).mono.comap_map]
  rw [src_unzipWord]
  exact list_ten_le_full (fun i hi => mul_le_full (hu i hi) (hv i hi))

theorem map_unzipTen (hu : ∀ i ∈ s, U i ≤ (X i).full) (hv : ∀ i ∈ s, V i ≤ (Y i).full) :
    (unzipTen s X Y).map (s.ten fun i => U i * V i) = s.ten U * s.ten V :=
  map_unzipWord (l := s.toList) (by simpa using hu) (by simpa using hv)

theorem comap_unzipTen (hu : ∀ i ∈ s, U i ≤ (X i).full) (hv : ∀ i ∈ s, V i ≤ (Y i).full) :
    (unzipTen s X Y).comap (s.ten U * s.ten V) = s.ten fun i => U i * V i :=
  comap_unzipWord (l := s.toList) (by simpa using hu) (by simpa using hv)
end Ob
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Tensor.Route.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet} [C.Tensor] {ι : Type*}
variable {X Y : ι → C.Ob} {l k : List ι} {f g : C.Arr}
namespace Route

theorem on (h : Route X l k f) : (Sheet.Arr.On f (l.ten X) (k.ten X)) := by
  induction h <;> (first | (expose_names; exact on_iff.mpr ⟨src_id (List.ten l_1 X), tgt_id (List.ten l_1 X)⟩) | (expose_names; exact on_iff.mpr ⟨Eq.trans (src_swap (List.ten l_1 X) (List.ten k_1 X)) (Eq.symm (List.ten_append l_1 k_1 X)), Eq.trans (tgt_swap (List.ten l_1 X) (List.ten k_1 X)) (Eq.symm (List.ten_append k_1 l_1 X))⟩) | (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul a b) (Eq.trans (congrArg (fun x => x * b.src) (on_iff.mp a_ih).left) (congrArg (fun x => List.ten l_1 X * x) (on_iff.mp a_ih_1).left))) (Eq.symm (List.ten_append l_1 k_1 X)), Eq.trans (Eq.trans (tgt_mul a b) (Eq.trans (congrArg (fun x => x * b.tgt) (on_iff.mp a_ih).right) (congrArg (fun x => List.ten l' X * x) (on_iff.mp a_ih_1).right))) (Eq.symm (List.ten_append l' k' X))⟩) | (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp b a) (on_iff.mp a_ih_1).left, Eq.trans (tgt_comp b a) (on_iff.mp a_ih).right⟩))

theorem iso (h : Route X l k f) : f.Iso := by
  induction h with
  | id | swap | mul => (first | (expose_names; exact iso_id (List.ten l_1 X)) | (expose_names; exact iso_swap (List.ten l_1 X) (List.ten k_1 X)) | (expose_names; exact Iso.mul a_ih a_ih_1))
  | comp h g _ _ =>
    have := h.on
    have := g.on
    (expose_names; exact Iso.comp a_ih a_ih_1 (Eq.trans (on_iff.mp this).right (Eq.symm (on_iff.mp this_1).left)))

theorem perm (h : Route X l k f) : l.Perm k := by
  induction h with
  | id => exact .refl _
  | swap => exact List.perm_append_comm
  | mul _ _ h g => exact h.append g
  | comp _ _ h g => exact g.trans h

theorem cons (h : Route X l k f) (i : ι) :
    Route X (i :: l) (i :: k) ((X i).id * f) := by
  simpa using (Route.id [i]).mul h

theorem exists_of_perm (X : ι → C.Ob) (h : l.Perm k) : ∃ f, Route X l k f := by
  induction h with
  | nil => exact ⟨_, .id []⟩
  | cons i _ ih =>
    obtain ⟨_,r⟩ := ih
    exact ⟨_, r.cons i⟩
  | swap i j l => exact ⟨_, .mul (.swap [j] [i]) (.id l)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_,r⟩ := ih₁
    obtain ⟨_,s⟩ := ih₂
    exact ⟨_, s.comp r⟩

theorem congr (h : Route X l k f) (e : ∀ i ∈ l, X i = Y i) :
    Route Y l k f := by
  induction h with
  | id => rw [List.ten_congr e]; exact .id _
  | swap =>
    rw [List.forall_mem_append] at e
    rw [List.ten_congr e.1, List.ten_congr e.2]
    exact .swap ..
  | mul _ _ h g =>
    rw [List.forall_mem_append] at e
    exact .mul (h e.1) (g e.2)
  | comp _ r h g =>
    exact .comp (h fun _ hi => e _ (r.perm.mem_iff.mpr hi)) (g e)

theorem unzipP (h : Route (fun i => X i * Y i) l k f) :
    ∃ a b, Route X l k a ∧ Route Y l k b ∧
      (Sheet.Arr.comp (unzipWord k X Y) f) = (Sheet.Arr.comp (a*b) (unzipWord l X Y)) := by
  induction h with
  | id =>
    refine ⟨_, _, .id _, .id _, ?_⟩
    (focus (rewrite [← id_mul, id_comp, comp_id]; rotate_left; (expose_names; exact src_unzipWord l_1 X Y); (expose_names; exact tgt_unzipWord l_1 X Y); try with_reducible rfl))
  | swap l k =>
    refine ⟨_, _, .swap .., .swap .., ?_⟩
    rw [unzipWord_append, unzipWord_append, comp_assoc,
      ← swap_nat_on (unzipWord_on ..) (unzipWord_on ..),
      ← comp_assoc, interchange_swap_rows, comp_assoc]
  | mul r s h g =>
    obtain ⟨a,b,ra,rb,e⟩ := h
    obtain ⟨c,d,rc,rd,e'⟩ := g
    refine ⟨_, _, ra.mul rc, rb.mul rd, ?_⟩
    have := r.on
    have := s.on
    have := ra.on
    have := rb.on
    have := rc.on
    have := rd.on
    (focus (rewrite [unzipWord_append, unzipWord_append, comp_assoc, ← comp_mul_comp,
      e, e', comp_mul_comp, ← comp_assoc, interchange_nat_on ra.on rb.on rc.on rd.on,
      comp_assoc]; rotate_left; (expose_names; exact Eq.trans (tgt_unzipWord l_1 X Y) (Eq.symm (Eq.trans (src_mul a b) (Eq.trans (congrArg (fun x => x * b.src) (on_iff.mp this_3).left) (congrArg (fun x => List.ten l_1 X * x) (on_iff.mp this_4).left))))); (expose_names; exact Eq.trans (tgt_unzipWord k_1 X Y) (Eq.symm (Eq.trans (src_mul c d) (Eq.trans (congrArg (fun x => x * d.src) (on_iff.mp this_5).left) (congrArg (fun x => List.ten k_1 X * x) (on_iff.mp this).left))))); (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (src_unzipWord l' X Y))); (expose_names; exact Eq.trans (on_iff.mp this_2).right (Eq.symm (src_unzipWord k' X Y))); try with_reducible rfl))
  | comp _ _ h g =>
    obtain ⟨a,b,ra,rb,e⟩ := h
    obtain ⟨c,d,rc,rd,e'⟩ := g
    refine ⟨_, _, ra.comp rc, rb.comp rd, ?_⟩
    have := ra.on
    have := rb.on
    have := rc.on
    have := rd.on
    (focus (rewrite [← comp_assoc, e, comp_assoc, e', ← comp_assoc, ← comp_mul_comp]; rotate_left; (expose_names; exact Eq.trans (on_iff.mp this_3).right (Eq.symm (on_iff.mp this_1).left)); (expose_names; exact Eq.trans (on_iff.mp this).right (Eq.symm (on_iff.mp this_2).left)); try with_reducible rfl))

private theorem apart_aux (W : C.Ob) (a : ∀ i ∈ l, (X i).Apart W) :
    (l.ten X).Apart W := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.forall_mem_cons] at a
    rw [List.ten_cons]
    exact a.1.mul_left (ih a.2)

theorem eq_id_of_apart (h : Route X l k f)
    (a : l.Pairwise fun i j => (X i).Apart (X j)) :
    f = (l.ten X).id := by
  induction h with
  | id => rfl
  | swap l k =>
    rw [List.ten_append]
    have c := (List.pairwise_append.mp a).2.2
    apply Apart.swap
    exact apart_aux _ fun i hi => (apart_aux _ fun j hj => (c i hi j hj).symm).symm
  | mul _ _ h g =>
    obtain ⟨b,c,_⟩ := List.pairwise_append.mp a
    rw [List.ten_append, h b, g c, id_mul]
  | comp _ r h g =>
    rw [h (a.perm r.perm Apart.symm), id_comp r.on.tgt, g a]

private theorem eq_of_apart (h : Route X l k f) (r : Route X l k g) (nd : l.Nodup)
    (a : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → (X i).Apart (X j)) :
    f = g := by
  have p : l.Pairwise fun i j => (X i).Apart (X j) :=
    nd.imp_of_mem fun hi hj => a _ hi _ hj
  rw [h.eq_id_of_apart p, r.eq_id_of_apart p]

theorem unique (r : Route X l k f) (t : Route X l k g) (nd : l.Nodup) :
    f = g := by
  classical
  suffices ∀ s : Finset ι, (∀ i ∈ l, i ∉ s → X i = 1) → f = g from
    this l.toFinset (fun i hi h => False.elim (h (List.mem_toFinset.mpr hi)))
  intro s
  induction s using Finset.induction_on generalizing X f g with
  | empty =>
    intro H
    apply eq_of_apart r t nd
    intro i hi _ _ _
    rw [H i hi (by simp)]
    apply one_apart
  | insert x s _ ih =>
    intro H
    let Y (i : ι) := if i = x then 1 else X i
    let Z (i : ι) := if i = x then X i else 1
    have e : X = fun i => Y i * Z i := by funext i; unfold Y Z; split <;> simp
    rw [e] at r t
    obtain ⟨a,b,ra,rb,rf⟩ := r.unzipP
    obtain ⟨c,d,rc,rd,tg⟩ := t.unzipP
    have hac : a = c := by
      apply ih ra rc
      intro i hi hn
      unfold Y
      split
      · rfl
      · rename_i h
        exact H i hi (by simpa [h] using hn)
    have hbd : b = d := by
      apply eq_of_apart rb rd nd
      intro i _ j _ ne
      unfold Z
      by_cases h : i = x
      · subst i
        simp [Ne.symm ne]
      · simp [h]
    have := r.on
    have := t.on
    apply (iso_unzipWord k Y Z).mono.cancel (by (expose_names; exact Eq.trans (on_iff.mp this_1).right (Eq.symm (src_unzipWord k Y Z)))) (by exact Eq.trans (on_iff.mp this).right (Eq.symm (src_unzipWord k Y Z)))
    rw [rf, tg, hac, hbd]
end Route

theorem route_weave (X : ι → C.Ob) (p : l.Perm k) (nd : l.Nodup) :
    Route X l k (weave X l k) := by
  apply pick_spec
  obtain ⟨a,r⟩ := Route.exists_of_perm X p
  exact ⟨a, ⟨r.on, r⟩, fun _ h => h.2.unique r nd⟩

theorem Route.weave_eq (r : Route X l k f) (nd : l.Nodup) :
    weave X l k = f := (route_weave X r.perm nd).unique r nd
variable (X)

theorem iso_weave (p : l.Perm k) (nd : l.Nodup) : (weave X l k).Iso :=
  (route_weave X p nd).iso

theorem weave_self (nd : l.Nodup) : weave X l l = (l.ten X).id :=
  (Route.id l).weave_eq nd

theorem weave_comp {m : List ι} (q : k.Perm m) (p : l.Perm k) (nd : l.Nodup) :
    (Sheet.Arr.comp (weave X k m) (weave X l k)) = weave X l m :=
  (((route_weave X q (p.nodup nd)).comp (route_weave X p nd)).weave_eq nd).symm

theorem inv_weave (p : l.Perm k) (nd : l.Nodup) : (weave X l k).inv = weave X k l :=
  (iso_weave X p nd).inv_eq_of_right (by exact Eq.trans (tgt_weave X k l) (Eq.symm (src_weave X l k))) (by
    rw [weave_comp X p p.symm (p.nodup nd), weave_self X (p.nodup nd), tgt_weave])

theorem weave_swap (nd : (l ++ k).Nodup) :
    weave X (l ++ k) (k ++ l) = (l.ten X).swap (k.ten X) :=
  (Route.swap l k).weave_eq nd

theorem weave_append {l' k' : List ι} (p : l.Perm l') (q : k.Perm k') (nd : (l ++ k).Nodup) :
    weave X (l ++ k) (l' ++ k') = weave X l l' * weave X k k' := by
  have h := List.nodup_append'.mp nd
  exact ((route_weave X p h.1).mul (route_weave X q h.2.1)).weave_eq nd

theorem weave_of_apart (p : l.Perm k) (nd : l.Nodup)
    (a : l.Pairwise fun i j => (X i).Apart (X j)) :
    weave X l k = (l.ten X).id :=
  (route_weave X p nd).eq_id_of_apart a

theorem unzipWord_weave (Y : ι → C.Ob) (p : l.Perm k) (nd : l.Nodup) :
    (Sheet.Arr.comp (unzipWord k X Y) (weave (fun i => X i * Y i) l k)) =
      (Sheet.Arr.comp (weave X l k * weave Y l k) (unzipWord l X Y)) := by
  obtain ⟨a,b,ra,rb,e⟩ := (route_weave (fun i => X i * Y i) p nd).unzipP
  rw [e, ra.weave_eq nd, rb.weave_eq nd]
variable {X}

theorem weave_congr (p : l.Perm k) (nd : l.Nodup) (h : ∀ i ∈ l, X i = Y i) :
    weave X l k = weave Y l k :=
  (((route_weave X p nd).congr h).weave_eq nd).symm
variable {κ : Type*} {Z : κ → C.Ob}

theorem Route.substitute (r : Route X l k f) (m : ι → List κ)
    (hx : ∀ i ∈ l, X i = (m i).ten Z) :
    Route Z (l.flatMap m) (k.flatMap m) f := by
  have g := r.congr hx
  clear r hx
  induction g with
  | id => rw [← List.ten_flatMap]; exact .id _
  | swap =>
    rw [List.flatMap_append, List.flatMap_append, ← List.ten_flatMap, ← List.ten_flatMap]
    exact .swap ..
  | mul _ _ h g => rw [List.flatMap_append, List.flatMap_append]; exact h.mul g
  | comp _ _ h g => exact h.comp g

theorem Route.flatMap {m : ι → List κ} (r : Route (fun i => (m i).ten Z) l k f) :
    Route Z (l.flatMap m) (k.flatMap m) f :=
  r.substitute m (fun _ _ => rfl)

theorem Route.rename (r : Route X l k f) (e : ι → κ)
    (hx : ∀ i ∈ l, X i = Z (e i)) :
    Route Z (l.map e) (k.map e) f := by
  have h (w : List ι) : w.flatMap (fun i => [e i]) = w.map e := by
    induction w <;> simp_all only [List.flatMap_nil, List.map_nil, List.flatMap_cons,
      List.map_cons, List.cons_append, List.nil_append]
  simpa only [h] using r.substitute (Z := Z) (fun i => [e i]) (by simpa using hx)

theorem Route.map {e : ι → κ} (r : Route (fun i => Z (e i)) l k f) :
    Route Z (l.map e) (k.map e) f :=
  r.rename e (fun _ _ => rfl)

theorem Route.list_ten {m n : ι → List κ} {a : ι → C.Arr}
    (h : ∀ i ∈ l, Route Z (m i) (n i) (a i)) :
    Route Z (l.flatMap m) (l.flatMap n) (l.ten a) := by
  induction l with
  | nil => simpa [id_one] using Route.id (X := Z) []
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons, List.flatMap_cons, List.ten_cons]
    exact h.1.mul (ih h.2)

theorem Route.ten {s : Finset ι} {m n : ι → List κ} {a : ι → C.Arr}
    (h : ∀ i ∈ s, Route Z (m i) (n i) (a i)) :
    Route Z (s.toList.flatMap m) (s.toList.flatMap n) (s.ten a) :=
  Route.list_ten (by simpa using h)

theorem Route.inv (r : Route X l k f) : Route X k l f.inv := by
  induction r with
  | id l =>
    have h : (l.ten X).id.inv = (l.ten X).id :=
      (iso_id _).inv_eq_of_right (by exact Eq.trans (tgt_id (List.ten l X)) (Eq.symm (src_id (List.ten l X)))) (by (focus (rewrite [id_comp, tgt_id]; rotate_left; exact tgt_id (List.ten l X); try with_reducible rfl)))
    rw [h]
    exact .id _
  | swap => rw [inv_swap]; exact .swap ..
  | mul r t h g => rw [r.iso.inv_mul t.iso]; exact h.mul g
  | comp r t h g =>
    rw [inv_comp_eq r.iso t.iso (t.on.tgt.trans r.on.src.symm)]
    exact g.comp h

theorem Route.nat (r : Route X l k f) {a : ι → C.Arr} (ha : ∀ i ∈ l, (Sheet.Arr.On (a i) (X i) (Y i))) :
    ∃ b, Route Y l k b ∧ (Sheet.Arr.comp (k.ten a) f) = (Sheet.Arr.comp b (l.ten a)) := by
  induction r with
  | id =>
    refine ⟨_, .id _, ?_⟩
    rw [comp_id (list_ten_on ha).src, id_comp (list_ten_on ha).tgt]
  | swap =>
    rw [List.forall_mem_append] at ha
    refine ⟨_, .swap .., ?_⟩
    rw [List.ten_append, List.ten_append,
      swap_nat_on (list_ten_on ha.1) (list_ten_on ha.2)]
  | comp _ t h g =>
    obtain ⟨_,rb,e⟩ := h (fun i hi => ha i (t.perm.mem_iff.mpr hi))
    obtain ⟨_,rc,w⟩ := g ha
    exact ⟨_, rb.comp rc, by rw [← comp_assoc, e, comp_assoc, w, comp_assoc]⟩
  | mul r t h g =>
    rw [List.forall_mem_append] at ha
    obtain ⟨_,rb,e⟩ := h ha.1
    obtain ⟨_,rc,w⟩ := g ha.2
    refine ⟨_, rb.mul rc, ?_⟩
    rw [List.ten_append, List.ten_append, ← comp_mul_comp, e, w, comp_mul_comp]
    · exact (list_ten_on ha.1).tgt.trans rb.on.src.symm
    · exact (list_ten_on ha.2).tgt.trans rc.on.src.symm
    · exact r.on.tgt.trans
        (list_ten_on (fun i hi => ha.1 i (r.perm.mem_iff.mpr hi))).src.symm
    · exact t.on.tgt.trans
        (list_ten_on (fun i hi => ha.2 i (t.perm.mem_iff.mpr hi))).src.symm

theorem weave_nat_on {a : ι → C.Arr} (p : l.Perm k) (nd : l.Nodup)
    (ha : ∀ i ∈ l, (Sheet.Arr.On (a i) (X i) (Y i))) :
    (Sheet.Arr.comp (weave Y l k) (l.ten a)) = (Sheet.Arr.comp (k.ten a) (weave X l k)) := by
  obtain ⟨_,rb,e⟩ := (route_weave X p nd).nat ha
  rw [e, rb.weave_eq nd]

theorem weave_nat (a : ι → C.Arr) (p : l.Perm k) (nd : l.Nodup) :
    (Sheet.Arr.comp (weave (fun i => (a i).tgt) l k) (l.ten a)) =
      (Sheet.Arr.comp (k.ten a) (weave (fun i => (a i).src) l k)) :=
  weave_nat_on p nd (fun _ _ => ⟨rfl, rfl⟩)
open Cut
variable [C.Rectangle] {U : ι → C.Cut}

theorem Route.map_ten (r : Route X l k f) (hu : ∀ i ∈ l, U i ≤ (X i).full) :
    f.map (l.ten U) = k.ten U := by
  induction r with
  | id => rw [map_id, inf_of_le_left (list_ten_le_full hu)]
  | swap =>
    rw [List.forall_mem_append] at hu
    rw [List.ten_append, List.ten_append,
      map_swap_mul (list_ten_le_full hu.1) (list_ten_le_full hu.2)]
  | mul r t h g =>
    rw [List.forall_mem_append] at hu
    rw [List.ten_append, List.ten_append, map_mul_cut, h hu.1, g hu.2]
    · rw [r.on.src]; exact list_ten_le_full hu.1
    · rw [t.on.src]; exact list_ten_le_full hu.2
  | comp _ t h g =>
    rw [map_comp, g hu, h (fun i hi => hu i (t.perm.mem_iff.mpr hi))]

theorem map_weave (p : l.Perm k) (nd : l.Nodup) (hu : ∀ i ∈ l, U i ≤ (X i).full) :
    (weave X l k).map (l.ten U) = k.ten U :=
  (route_weave X p nd).map_ten hu

theorem comap_weave (p : l.Perm k) (nd : l.Nodup) (hu : ∀ i ∈ l, U i ≤ (X i).full) :
    (weave X l k).comap (k.ten U) = l.ten U := by
  rw [← map_weave p nd hu, (iso_weave X p nd).mono.comap_map]
  rw [src_weave]
  exact list_ten_le_full hu
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Weave.Group.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Finset Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
open Finset
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*}
variable {S T U : C.Weave ι}
section
variable [C.Tensor]
namespace Good

theorem src_unit (h : S.Good) : S.unit.src = 1 := h.unit_on.src

theorem tgt_unit (h : S.Good) : S.unit.tgt = S.obj ∅ := h.unit_on.tgt

theorem src_mul (h : S.Good) (s t) :
    (S.mul s t).src = S.obj s * S.obj t := (h.mul_on s t).src

theorem tgt_mul (h : S.Good) [DecidableEq ι] (s t) :
    (S.mul s t).tgt = S.obj (s ∪ t) := (h.mul_on s t).tgt

theorem mul_unit (h : S.Good) (s) :
    (Sheet.Arr.comp (S.mul s ∅) ((S.obj s).id * S.unit)) = (S.obj s).id := by
  have hi : (Sheet.Arr.On ((S.obj s).id) (S.obj s) (S.obj s)) := by exact on_iff.mpr ⟨src_id (S.obj s), tgt_id (S.obj s)⟩
  (focus (rewrite [← h.comm (disjoint_empty_right s), comp_assoc, swap_nat_on hi h.unit_on,
     swap_one_right, comp_id, h.unit_mul]; rotate_left; exact Eq.trans (Arr.src_mul S.unit (S.obj s).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (S.obj s).id.src) (src_unit h)) (congrArg (fun x => 1 * x) (src_id (S.obj s)))) (one_mul (S.obj s))); try with_reducible rfl))
end Good

theorem Good.hom_id (h : S.Good) : S.Hom S fun s => (S.obj s).id where
  typed _ := by (expose_names; exact on_iff.mpr ⟨src_id (S.obj x), tgt_id (S.obj x)⟩)
  unit := by (focus (rewrite [id_comp]; rotate_left; exact tgt_unit h; try with_reducible rfl))
  mul _ := by (focus (rewrite [id_comp, ← id_mul, comp_id]; rotate_left; (expose_names; exact src_mul h s t); (expose_names; exact tgt_mul h s t); try with_reducible rfl))
namespace Hom
variable {F G : Finset ι → C.Arr}

theorem src (h : S.Hom T F) (s) : (F s).src = S.obj s := (h.typed s).src

theorem tgt (h : S.Hom T F) (s) : (F s).tgt = T.obj s := (h.typed s).tgt

theorem comp (g : T.Hom U G) (f : S.Hom T F) :
    S.Hom U (fun s => (Sheet.Arr.comp (G s) (F s))) where
  typed s := by have := g.typed s; have := f.typed s; (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (G s) (F s)) (on_iff.mp this).left, Eq.trans (tgt_comp (G s) (F s)) (on_iff.mp this_1).right⟩)
  unit := by rw [comp_assoc, f.unit, g.unit]
  mul d := by
    have := g.typed
    have := f.typed
    (focus (rewrite [comp_assoc, f.mul d, ← comp_assoc, g.mul d, comp_assoc, comp_mul_comp]; rotate_left; (expose_names; exact Eq.trans ((fun s => (on_iff.mp (this s)).right) s) (Eq.symm ((fun s => (on_iff.mp (this_1 s)).left) s))); (expose_names; exact Eq.trans ((fun s => (on_iff.mp (this s)).right) t) (Eq.symm ((fun s => (on_iff.mp (this_1 s)).left) t))); try with_reducible rfl))

theorem inv (f : S.Hom T F) (hs : S.Good) (ht : T.Good) (h : ∀ s, (F s).Iso) :
    T.Hom S (fun s => (F s).inv) where
  typed s := by have := f.typed s; exact on_iff.mpr ⟨Eq.trans (src_inv (F s)) (on_iff.mp this).right, Eq.trans (tgt_inv (F s)) (on_iff.mp this).left⟩
  unit := by
    have := f.typed
    (focus (rewrite [← f.unit, ← comp_assoc, (h _).inv_comp, id_comp]; rotate_left; exact Eq.trans (Good.tgt_unit hs) (Eq.symm ((fun s => (on_iff.mp (this s)).left) ∅)); try with_reducible rfl))
  mul {inst s t} d := by
    have := f.typed
    apply (h (s ∪ t)).mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp (F (s ∪ t)).inv (T.mul s t)) (Eq.trans (tgt_inv (F (s ∪ t))) ((fun s => (on_iff.mp (this s)).left) (s ∪ t)))) (Eq.symm ((fun s => (on_iff.mp (this s)).left) (s ∪ t)))) (by exact Eq.trans (Eq.trans (tgt_comp (S.mul s t) ((F s).inv * (F t).inv)) (Good.tgt_mul hs s t)) (Eq.symm ((fun s => (on_iff.mp (this s)).left) (s ∪ t))))
    (focus (rewrite [← comp_assoc, (h _).comp_inv, id_comp, ← comp_assoc, f.mul d, comp_assoc,
      ← Iso.inv_mul, Iso.comp_inv, comp_id]; rotate_left; exact Eq.trans (Good.src_mul ht s t) (Eq.symm (Eq.trans (tgt_mul (F s) (F t)) (Eq.trans (congrArg (fun x => x * (F t).tgt) ((fun s => (on_iff.mp (this s)).right) s)) (congrArg (fun x => T.obj s * x) ((fun s => (on_iff.mp (this s)).right) t))))); exact Iso.mul (h s) (h t); exact h s; exact h t; exact Eq.trans (Good.tgt_mul ht s t) (Eq.symm ((fun s => (on_iff.mp (this s)).right) (s ∪ t))); try with_reducible rfl))

theorem empty (f : S.Hom T F) (hs : S.Good) :
    F ∅ = (Sheet.Arr.comp T.unit S.unit.inv) := by
  have := f.typed
  (focus (rewrite [← f.unit, comp_assoc, Iso.comp_inv, comp_id]; rotate_left; exact Eq.trans ((fun s => (on_iff.mp (this s)).left) ∅) (Eq.symm (Good.tgt_unit hs)); exact hs.unit_iso; try with_reducible rfl))

theorem union (f : S.Hom T F) (hs : S.Good)
    [DecidableEq ι] {s t} (d : Disjoint s t) :
    F (s ∪ t) = (Sheet.Arr.comp (T.mul s t) ((Sheet.Arr.comp (F s * F t) ((S.mul s t).inv)))) := by
  have := f.typed
  (focus (rewrite [← comp_assoc, ← f.mul d, comp_assoc, Iso.comp_inv, comp_id]; rotate_left; exact Eq.trans ((fun s => (on_iff.mp (this s)).left) (s ∪ t)) (Eq.symm (Good.tgt_mul hs s t)); exact hs.mul_iso d; try with_reducible rfl))

theorem induct (f : S.Hom T F) (hs : S.Good)
    [DecidableEq ι] {s : Finset ι} (P : Finset ι → C.Arr → Prop)
    (single : ∀ i ∈ s, P {i} (F {i}))
    (empty : P ∅ ((Sheet.Arr.comp T.unit S.unit.inv)))
    (union : ∀ a b, Disjoint a b → a ⊆ s → b ⊆ s → P a (F a) → P b (F b) →
      P (a ∪ b) ((Sheet.Arr.comp (T.mul a b) ((Sheet.Arr.comp (F a * F b) ((S.mul a b).inv)))))) :
    P s (F s) := by
  suffices ∀ t ⊆ s, P t (F t) from this s Subset.rfl
  intro t h
  induction t using Finset.induction_on with
  | empty => rwa [f.empty hs]
  | @insert i t hi ih =>
    rw [← singleton_union, f.union hs (disjoint_singleton_left.mpr hi)]
    obtain ⟨hsingle, hsub⟩ := insert_subset_iff.mp h
    exact union _ _ (disjoint_singleton_left.mpr hi) (singleton_subset_iff.mpr hsingle)
      hsub (single i hsingle) (ih hsub)

theorem eq (f : S.Hom T F) (g : S.Hom T G) (hs : S.Good)
    {s : Finset ι} (h : ∀ i ∈ s, F {i} = G {i}) :
    F s = G s :=
  f.induct hs (fun t x => x = G t) h (g.empty hs).symm
    fun a b d _ _ ha hb => by rw [ha, hb,← g.union hs d]

theorem iso (f : S.Hom T F) (hs : S.Good) (ht : T.Good)
    {s : Finset ι} (h : ∀ i ∈ s, (F {i}).Iso) :
    (F s).Iso := by
  have := f.typed
  apply f.induct hs (fun _ x => x.Iso) h
  · exact Iso.comp ht.unit_iso (Iso.inv hs.unit_iso) (Eq.trans (Eq.trans (tgt_inv S.unit) (Good.src_unit hs)) (Eq.symm (Good.src_unit ht)))
  intro a b d _ _ ha hb
  exact Iso.comp (ht.mul_iso d) (Iso.comp (Iso.mul ha hb) (Iso.inv (hs.mul_iso d)) (Eq.trans (Eq.trans (tgt_inv (S.mul a b)) (Good.src_mul hs a b)) (Eq.symm (Eq.trans (src_mul (F a) (F b)) (Eq.trans (congrArg (fun x => x * (F b).src) ((fun s => (on_iff.mp (this s)).left) a)) (congrArg (fun x => S.obj a * x) ((fun s => (on_iff.mp (this s)).left) b))))))) (Eq.trans (Eq.trans (tgt_comp (F a * F b) (S.mul a b).inv) (Eq.trans (tgt_mul (F a) (F b)) (Eq.trans (congrArg (fun x => x * (F b).tgt) ((fun s => (on_iff.mp (this s)).right) a)) (congrArg (fun x => T.obj a * x) ((fun s => (on_iff.mp (this s)).right) b))))) (Eq.symm (Good.src_mul ht a b)))
end Hom
end
section Group
open scoped Function

theorem group_obj [DecidableEq ι] (S : C.Weave ι) (p : κ → Finset ι) (s : Finset κ) :
    (S.group p).obj s = S.obj (s.biUnion p) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) ‹DecidableEq ι›
  rfl

theorem group_mul [DecidableEq ι] (S : C.Weave ι) (p : κ → Finset ι) (s t : Finset κ) :
    (S.group p).mul s t = S.mul (s.biUnion p) (t.biUnion p) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) ‹DecidableEq ι›
  rfl

theorem group_unit (S : C.Weave ι) (p : κ → Finset ι) :
    (S.group p).unit = S.unit := rfl

@[simp] theorem group_obj_singleton (S : C.Weave ι) (p : κ → Finset ι) (i : κ) :
    (S.group p).obj {i} = S.obj (p i) := by rw [group_obj, singleton_biUnion]

@[simp] theorem group_singletons (S : C.Weave ι) :
    S.group (fun i => {i}) = S := by
  apply Weave.ext <;> intros <;> simp [group_unit, group_obj, group_mul]

theorem group_group {τ : Type*} [DecidableEq ι] (S : C.Weave ι)
    (p : κ → Finset ι) (q : τ → Finset κ) :
    (S.group p).group q = S.group (fun i => (q i).biUnion p) := by
  apply Weave.ext <;> intros <;> simp [group_unit, group_obj, group_mul, biUnion_biUnion]

private theorem disj [DecidableEq ι] {p : κ → Finset ι} (hp : Pairwise (Disjoint on p))
    {s t : Finset κ} (d : Disjoint s t) :
    Disjoint (s.biUnion p) (t.biUnion p) := by
  rw [disjoint_left]
  intro i h k
  obtain ⟨a, ha, hia⟩ := mem_biUnion.mp h
  obtain ⟨b, hb, hib⟩ := mem_biUnion.mp k
  have hab : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
  exact disjoint_left.mp (hp hab) hia hib
variable [C.Tensor] {p : κ → Finset ι}

theorem Good.group (h : S.Good) (hp : Pairwise (Disjoint on p)) :
    (S.group p).Good where
  unit_on := by rw [group_unit, group_obj, biUnion_empty]; exact h.unit_on
  mul_on s t := by
    simp only [group_mul, group_obj, union_biUnion]
    exact h.mul_on _ _
  unit_iso := h.unit_iso
  mul_iso d := by rw [group_mul]; exact h.mul_iso (disj hp d)
  comm d := by simp only [group_obj, group_mul]; exact h.comm (disj hp d)
  unit_mul s := by rw [group_mul, group_unit, group_obj, biUnion_empty, h.unit_mul]
  assoc d e f := by
    simp only [group_obj, group_mul, union_biUnion]
    exact h.assoc (disj hp d) (disj hp e) (disj hp f)

theorem Hom.group {F : Finset ι → C.Arr} (h : S.Hom T F)
    (hp : Pairwise (Disjoint on p)) [DecidableEq ι] :
    (S.group p).Hom (T.group p) (fun s => F (s.biUnion p)) where
  typed _ := by rw [group_obj, group_obj]; exact h.typed _
  unit := by rw [group_unit, group_unit, biUnion_empty]; exact h.unit
  mul d := by rw [group_mul, group_mul, union_biUnion]; exact h.mul (disj hp d)

theorem IsRect.group [C.Rectangle] {G : Finset ι → C.Cut}
    (h : S.IsRect G) (hp : Pairwise (Disjoint on p)) [DecidableEq ι] :
    (S.group p).IsRect (fun s => G (s.biUnion p)) where
  le _ := by rw [group_obj]; exact h.le _
  empty := by rw [group_obj, biUnion_empty]; exact h.empty
  mul d := by rw [group_mul, union_biUnion]; exact h.mul (disj hp d)
end Group
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
end
end

-- C08.Split.Inc.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
open Sheet Ob Arr
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Rectangle]
section
variable {X Y Z S T : C.Ob}

def byFactor (S : C.Ob) (a : C.Arr) (ha : (Sheet.Arr.On a (X * S) Y)) (ai : a.Iso) : Slot X Y :=
  (ofIso a ha ai).comp (right X S)

theorem byFactor_one (a : C.Arr) (ha : (Sheet.Arr.On a (X * 1) Y)) (ai : a.Iso) :
    byFactor 1 a ha ai = ofIso a (by exact on_iff.mpr ⟨Eq.trans (on_iff.mp ha).left (mul_one X), (on_iff.mp ha).right⟩) ai := by
  rw [byFactor, right_one, ofIso_comp_eq]

theorem byFactor_change {a b : C.Arr}
    (ha : (Sheet.Arr.On a (X * S) Y)) (ai : a.Iso) (hb : (Sheet.Arr.On b T S)) (bi : b.Iso) :
    byFactor S a ha ai = byFactor T ((Sheet.Arr.comp a (X.id * b))) (by exact on_iff.mpr ⟨Eq.trans (src_comp a (X.id * b)) (Eq.trans (src_mul X.id b) (Eq.trans (congrArg (fun x => x * b.src) (src_id X)) (congrArg (fun x => X * x) (on_iff.mp hb).left))), Eq.trans (tgt_comp a (X.id * b)) (on_iff.mp ha).right⟩) (by exact Iso.comp ai (Iso.mul (iso_id X) bi) (Eq.trans (Eq.trans (tgt_mul X.id b) (Eq.trans (congrArg (fun x => x * b.tgt) (tgt_id X)) (congrArg (fun x => X * x) (on_iff.mp hb).right))) (Eq.symm (on_iff.mp ha).left))) := by
  rw [byFactor, byFactor, ← comp_ofIso a ha ai _ ((show (Sheet.Arr.On X.id X X) by exact on_iff.mpr ⟨src_id X, tgt_id X⟩).mul hb) (by exact Iso.mul (iso_id X) bi),
    comp_assoc, right_iso (show (Sheet.Arr.On X.id X X) by exact on_iff.mpr ⟨src_id X, tgt_id X⟩) hb (by exact iso_id X) bi]
  rw [show ofIso X.id .. = ofEq rfl from rfl, comp_ofEq_refl]

theorem byFactor_comp {a b : C.Arr}
    (ha : (Sheet.Arr.On a (X * S) Y)) (ai : a.Iso) (hb : (Sheet.Arr.On b (Y * T) Z)) (bi : b.Iso) :
    (byFactor T b hb bi).comp (byFactor S a ha ai) =
      byFactor (S * T) ((Sheet.Arr.comp b (a * T.id))) (by exact on_iff.mpr ⟨Eq.trans (src_comp b (a * T.id)) (Eq.trans (src_mul a T.id) (Eq.trans (Eq.trans (congrArg (fun x => x * T.id.src) (on_iff.mp ha).left) (congrArg (fun x => X * S * x) (src_id T))) (mul_assoc X S T))), Eq.trans (tgt_comp b (a * T.id)) (on_iff.mp hb).right⟩) (by exact Iso.comp bi (Iso.mul ai (iso_id T)) (Eq.trans (Eq.trans (tgt_mul a T.id) (Eq.trans (congrArg (fun x => x * T.id.tgt) (on_iff.mp ha).right) (congrArg (fun x => Y * x) (tgt_id T)))) (Eq.symm (on_iff.mp hb).left))) := by
  unfold byFactor
  rw [comp_assoc, ← comp_assoc (right ..),
    ← right_iso ha (show (Sheet.Arr.On T.id T T) by exact on_iff.mpr ⟨src_id T, tgt_id T⟩) ai (by exact iso_id T), comp_assoc, ← comp_assoc,
    comp_ofIso, ← right_assoc, ← comp_assoc _ (ofEq _), ofIso_comp_eq]

theorem byFactor_congr {a b : C.Arr} {ha : (Sheet.Arr.On a (X * S) Y)} {ai : a.Iso}
    {hb : (Sheet.Arr.On b (X * T) Y)} {bi : b.Iso} (e : S = T) (f : a = b) :
    byFactor S a ha ai = byFactor T b hb bi := by cases e; cases f; rfl
end
variable {ι : Type*} {s t u : Finset ι} {w : C.Weave ι} (g : w.Good)

def inc (h : s ⊆ t) : Slot (w.obj s) (w.obj t) :=
  byFactor (w.obj (t \ s)) (w.mul s (t \ s))
    (by simpa only [Finset.union_sdiff_of_subset h] using g.mul_on s (t \ s))
    (g.mul_iso Finset.disjoint_sdiff)

theorem inc_eq [inst : DecidableEq ι] (h : s ⊆ t) (d : Disjoint s u) (e : s ∪ u = t) :
    inc g h = byFactor (w.obj u) (w.mul s u)
      (by rw [← e]; exact g.mul_on s u) (g.mul_iso d) := by
  have : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst inst
  unfold inc
  have eqn (a : Finset ι) (ha : ∀ i, i ∈ a ↔ i ∈ t ∧ i ∉ s) : a = u := by
    subst t
    ext i
    rw [ha, Finset.mem_union]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun k =>
      Finset.disjoint_left.mp d k h⟩⟩
  apply byFactor_congr
  · exact congrArg w.obj (eqn _ fun _ => Finset.mem_sdiff)
  · exact congrArg (w.mul s) (eqn _ fun _ => Finset.mem_sdiff)

theorem inc_union [DecidableEq ι] (d : Disjoint s t) :
    inc g (s := s) (t := s ∪ t) Finset.subset_union_left =
      (ofIso _ (g.mul_on s t) (g.mul_iso d)).comp (right _ _) :=
  inc_eq g _ d rfl

theorem inc_union_right [DecidableEq ι] (d : Disjoint s t) :
    inc g (s := t) (t := s ∪ t) Finset.subset_union_right =
      (ofIso _ (g.mul_on s t) (g.mul_iso d)).comp (left _ _) := by
  rw [inc_eq g _ d.symm (Finset.union_comm ..), left, ← comp_assoc, swap, comp_ofIso]
  exact byFactor_congr rfl (g.comm d.symm).symm

theorem inc_refl :
    inc g (s := s) (t := s) (by rfl) = ofEq rfl := by
  rw [inc_eq g _ (Finset.disjoint_empty_right _) (Finset.union_empty _),
    byFactor_change _ _ g.unit_on g.unit_iso]
  trans byFactor 1 (w.obj s).id (by exact on_iff.mpr ⟨Eq.trans (src_id (w.obj s)) (Eq.symm (mul_one (w.obj s))), tgt_id (w.obj s)⟩) (by exact iso_id (w.obj s))
  · exact byFactor_congr rfl (g.mul_unit s)
  · rw [byFactor_one]; rfl

private theorem triple (dst : Disjoint s t) (du : Disjoint (s ∪ t) u) :
    (inc g (s := s ∪ t) (t := s ∪ t ∪ u) Finset.subset_union_left).comp
      (inc g (s := s) Finset.subset_union_left) =
      inc g (Finset.subset_union_left.trans Finset.subset_union_left) := by
  obtain ⟨dsu, dtu⟩ := Finset.disjoint_union_left.mp du
  rw [inc_eq g _ du rfl, inc_eq g _ dst rfl, byFactor_comp,
    inc_eq g _ (Finset.disjoint_union_right.mpr ⟨dst, dsu⟩) (Finset.union_assoc ..).symm]
  symm
  rw [byFactor_change _ _ (g.mul_on t u) (g.mul_iso dtu)]
  exact byFactor_congr rfl (g.assoc dst dsu dtu).symm

theorem inc_trans (h : s ⊆ t) (k : t ⊆ u) :
    (inc g k).comp (inc g h) = inc g (h.trans k) := by
  have dec {v w : Finset ι} (h : v ⊆ w) : ∃ z, Disjoint v z ∧ v ∪ z = w :=
    ⟨w \ v, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h⟩
  obtain ⟨_, d, rfl⟩ := dec h
  obtain ⟨_, d', rfl⟩ := dec k
  exact triple g d d'
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.Slot
end
end
end

-- C08.Approx.Word.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
open Split Sheet Ob Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

structure Letter (C : Sheet) [C.Length] where
  color : ℕ
  idx : ℕ
  ob : C.Ob
  pos : 0 < ob.rk

structure Word (C : Sheet) [C.Tensor] [C.Length] where
  ls : List (Letter C)
  ob : C.Ob
  nodup : ls.Nodup
  eqn : ls.ten Letter.ob = ob
variable {C : Sheet} [C.Length]

theorem Letter.ext {x y : Letter C} (hc : x.color = y.color)
    (hi : x.idx = y.idx) (ho : x.ob = y.ob) : x = y := by
  cases x
  cases y
  congr

def Letter.move (σ : Equiv.Perm ℕ) (a : Letter C) : Letter C :=
  { a with color := σ a.color }

lemma Letter.inj (σ : Equiv.Perm ℕ) : Function.Injective (move (C := C) σ) := by
  intro a b h
  have i := congrArg idx h
  have o := congrArg ob h
  exact Letter.ext (σ.injective (congrArg color h)) i o
namespace Word
variable [C.Tensor]

def set (w : Word C) : Set (Letter C) := {a | a ∈ w.ls}

lemma fin (w : Word C) : w.set.Finite := List.finite_toSet _

instance : Preorder (Word C) := Preorder.lift set

lemma of_set {s : Set (Letter C)} (h : s.Finite) : ∃ w : Word C, w.set = s := by
  refine ⟨⟨_, _, h.toFinset.nodup_toList, rfl⟩, ?_⟩
  ext; simp [set]

lemma le_iff {v w : Word C} : v ≤ w ↔ v.set ⊆ w.set := Iff.rfl

instance : IsDirectedOrder (Word C) := by
  constructor
  intro a b
  obtain ⟨w,e⟩ := of_set (a.fin.union b.fin)
  refine ⟨w, ?_⟩
  rw [le_iff, le_iff, e]
  exact ⟨Set.subset_union_left, Set.subset_union_right⟩

def nil : Word C := ⟨[],1,List.nodup_nil,rfl⟩

instance : Nonempty (Word C) := ⟨nil⟩

def single (a : Letter C) : Word C := ⟨[a], a.ob, by simp, by simp⟩

def move (σ : Equiv.Perm ℕ) (w : Word C) : Word C :=
  ⟨w.ls.map (Letter.move σ), w.ob, w.nodup.map (Letter.inj _), by
    simpa [List.ten, Function.comp_def, Letter.move] using w.eqn⟩

def join (v w : Word C) (d : Disjoint v.set w.set) : Word C :=
  ⟨v.ls ++ w.ls, v.ob*w.ob,
    List.nodup_append'.mpr ⟨v.nodup, w.nodup, fun _ hx => Set.disjoint_left.mp d hx⟩,
    by rw [List.ten_append, v.eqn, w.eqn]⟩
variable {u v w : Word C}

@[simp] lemma set_join (d : Disjoint v.set w.set) :
    (v.join w d).set = v.set ∪ w.set := Set.ext fun _ => List.mem_append

@[simp] lemma set_single (a : Letter C) : (single a).set = {a} :=
  Set.ext fun _ => List.mem_singleton

@[simp] lemma set_move (σ) (v : Word C) : (move σ v).set = Letter.move σ '' v.set :=
  Set.ext fun _ => List.mem_map

lemma move_le (σ) (h : v ≤ w) : move σ v ≤ move σ w := by
  rw [le_iff, set_move, set_move]; exact Set.image_mono (le_iff.mp h)

lemma left_le (d : Disjoint v.set w.set) : v ≤ v.join w d := by
  rw [le_iff, set_join]; exact Set.subset_union_left

lemma right_le (d : Disjoint v.set w.set) : w ≤ v.join w d := by
  rw [le_iff, set_join]; exact Set.subset_union_right

def colors (w : Word C) := Letter.color '' w.set

lemma colors_join (d : Disjoint v.set w.set) : (v.join w d).colors = v.colors ∪ w.colors := by
  rw [colors, set_join, Set.image_union]; rfl

lemma colors_move (σ) (w : Word C) : (move σ w).colors = σ '' w.colors := by
  rw [colors, colors, set_move, Set.image_image, Set.image_image]; rfl

lemma disjoint_colors (h : Disjoint v.colors w.colors) : Disjoint v.set w.set :=
  Set.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)

lemma fresh (w : Word C) (X : C.Ob) (pos : 0 < X.rk) (i : ℕ) :
    ∃ n, (⟨i,n,X,pos⟩ : Letter C) ∉ w.set := by
  obtain ⟨n,h⟩ := (w.fin.image Letter.idx).exists_notMem
  exact ⟨n, fun hx => h ⟨_, hx, rfl⟩⟩

abbrev path (v w : Word C) := Route Letter.ob v.ls w.ls

lemma path_on {a} (h : path v w a) : (Sheet.Arr.On a v.ob w.ob) := by
  rw [← v.eqn, ← w.eqn]; exact h.on

lemma path_id (v : Word C) : path v v v.ob.id := by
  rw [← v.eqn]; exact Route.id _
variable [C.Rectangle]

lemma pos [C.ProductLength] (w : Word C) : 0 < w.ob.rk := by
  rw [← w.eqn]
  induction w.ls with
  | nil => rw [List.ten_nil, rk_one]; exact one_pos
  | cons a _ ih => rw [List.ten_cons, rk_mul]; exact mul_pos a.pos ih
open Slot

def Placed (v w : Word C) (s : Slot v.ob w.ob) : Prop :=
  ∃ (z : Word C) (a : C.Arr) (_ : Route Letter.ob (v.ls ++ z.ls) w.ls a)
    (h : (Sheet.Arr.On a (v.ob * z.ob) w.ob)) (i : a.Iso),
      s = byFactor z.ob a h i

lemma exists_placed (h : v ≤ w) : ∃ s, Placed v w s := by
  obtain ⟨z,e⟩ := of_set (w.fin.sdiff (t := v.set))
  have d : Disjoint v.set z.set := by rw [e]; exact Set.disjoint_sdiff_right
  have k : (v.join z d).set = w.set := by rw [set_join, e]; exact Set.union_sdiff_cancel (le_iff.mp h)
  obtain ⟨a,r⟩ := Route.exists_of_perm Letter.ob ((List.perm_ext_iff_of_nodup
    (v.join z d).nodup w.nodup).mpr (Set.ext_iff.mp k))
  exact ⟨_, z, a, r, path_on r, r.iso, rfl⟩

def embed (h : v ≤ w) : Slot v.ob w.ob := (exists_placed h).choose

lemma placed_embed (h : v ≤ w) : Placed v w (embed h) := (exists_placed h).choose_spec

lemma Placed.eq {s} (p : Placed v w s) (h : v ≤ w) : embed h = s := by
  obtain ⟨y,b,q,hb,ib,rfl⟩ := p
  obtain ⟨z,a,r,ha,ia,e⟩ := placed_embed h
  have perm : y.ls.Perm z.ls := (List.perm_append_left_iff _).mp (q.perm.trans r.perm.symm)
  obtain ⟨c,t⟩ := Route.exists_of_perm Letter.ob perm
  rw [e, byFactor_change ha ia (path_on t) t.iso]
  exact byFactor_congr rfl ((r.comp ((path_id v).mul t)).unique q (q.perm.symm.nodup w.nodup))

lemma embed_trans (h : u ≤ v) (k : v ≤ w) :
    embed (h.trans k) = (embed k).comp (embed h) := by
  apply Placed.eq
  obtain ⟨y,a,r,ha,ia,e⟩ := placed_embed h
  obtain ⟨z,b,t,hb,ib,f⟩ := placed_embed k
  have p := t.comp (r.mul (path_id z))
  rw [List.append_assoc] at p
  have d : Disjoint y.set z.set :=
    Set.disjoint_left.mpr fun _ hy =>
      (List.nodup_append'.mp (List.nodup_append'.mp (p.perm.symm.nodup w.nodup)).2.1).2.2 hy
  rw [e, f, byFactor_comp]
  exact ⟨y.join z d, _, p, _, _, rfl⟩

lemma embed_path {a} (h : v ≤ w) (r : path v w a) :
    embed h = ofIso a (path_on r) r.iso := by
  have ha := path_on r
  refine Placed.eq ⟨nil, a, ?_, show (Sheet.Arr.On a (v.ob * 1) w.ob) by exact on_iff.mpr ⟨Eq.trans (on_iff.mp ha).left (Eq.symm (mul_one v.ob)), (on_iff.mp ha).right⟩, r.iso, ?_⟩ _
  · rw [show nil.ls = ([] : List (Letter C)) from rfl, List.append_nil]; exact r
  · exact (byFactor_one ..).symm

lemma embed_refl (v : Word C) : embed (le_refl v) = ofEq rfl :=
  embed_path _ (path_id v)

lemma embed_first (d : Disjoint v.set w.set) :
    embed (left_le d) = right v.ob w.ob :=
  Placed.eq ⟨w, _, path_id (v.join w d), path_on (path_id _), (path_id _).iso,
    (ofEq_refl_comp _).symm⟩ _

omit [C.Rectangle] in
lemma path_swap (d : Disjoint v.set w.set) :
    path (v.join w d) (w.join v d.symm) (v.ob.swap w.ob) := by
  rw [← v.eqn, ← w.eqn]; exact Route.swap ..

lemma embed_second (d : Disjoint v.set w.set) :
    embed (right_le d) = left v.ob w.ob :=
  Placed.eq ⟨v, _, path_swap d.symm, _, _, rfl⟩ _

lemma embed_move (σ) (h : v ≤ w) :
    embed (move_le σ h) = embed h := by
  apply Placed.eq
  obtain ⟨z,a,r,ha,ia,e⟩ := placed_embed h
  refine ⟨move σ z, a, ?_, ha, ia, e⟩
  simpa [move] using (r.map (Z := Letter.ob) (e := Letter.move σ))
end Word
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.C08.Approx
end
end
end
