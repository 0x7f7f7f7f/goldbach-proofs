import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Chips
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StageGrid

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.Casting.Fork -/
noncomputable section FromC03CastingFork

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {ι κ τ υ : Type}

structure Fork (l : ι → τ) (r : κ → τ) : Prop where
  left : Function.Injective l
  right : Function.Injective r
  ne (i j) : l i ≠ r j
  cover (k) : (∃ i, l i = k) ∨ (∃ j, r j = k)

namespace Fork
variable {l : ι → τ} {r : κ → τ} (h : Fork l r)

lemma sum : Fork (Sum.inl : ι → ι ⊕ κ) Sum.inr :=
  ⟨fun _ _ e => Sum.inl.inj e, fun _ _ e => Sum.inr.inj e,
    by simp, by rintro (i|j) <;> simp⟩

def side (ι κ : Type) : Bool → Type
  | false => ι
  | true => κ

def both {M : Bool → Sort*} (x : M false) (y : M true) (b) : M b :=
  Bool.rec x y b

instance [Fintype ι] [Fintype κ] : ∀ b, Fintype (side ι κ b) :=
  both (inferInstanceAs (Fintype ι)) (inferInstanceAs (Fintype κ))

def ends (l : ι → τ) (r : κ → τ) : ∀ b, side ι κ b → τ := both l r

include h
lemma swap : Fork r l :=
  ⟨h.right,h.left,fun _ _ => (h.ne _ _).symm,fun k => (h.cover k).symm⟩

lemma divides : Divides (ends l r) where
  inj := both h.left h.right
  eq := by
    rintro (_|_) (_|_) i j e
    · rfl
    · exact (h.ne i j e).elim
    · exact (h.ne j i e.symm).elim
    · rfl
  cover k := (h.cover k).elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)

lemma exists_stitch (X : Type*) (p : ι → X) (q : κ → X) :
    ∃ g : τ → X, (∀ i, g (l i) = p i) ∧ (∀ j, g (r j) = q j) := by
  obtain ⟨g,hg⟩ := h.divides.exists_stitch X (both p q)
  exact ⟨g,hg false,hg true⟩

lemma exists_equiv {ι' κ' τ' : Type} {l' : ι' → τ'} {r' : κ' → τ'}
    (k : Fork l' r') (e : ι ≃ ι') (f : κ ≃ κ') :
    ∃ g : τ ≃ τ', (∀ i, g (l i) = l' (e i)) ∧ (∀ j, g (r j) = r' (f j)) := by
  obtain ⟨g,hg⟩ := h.divides.exists_equiv k.divides (both e f)
  exact ⟨g,hg false,hg true⟩

open Wire
variable {F : Frame} {A : F} [Fintype τ]

lemma ext_col {x y : Wire A τ υ} (hl : x * fwd A l = y * fwd A l)
    (hr : x * fwd A r = y * fwd A r) : x = y :=
  eq_of_cover h.divides x y (both hl hr)

lemma ll [DecidableEq ι] : back A l * fwd A l = 1 := back_fwd _ h.left
lemma rr [DecidableEq κ] : back A r * fwd A r = 1 := back_fwd _ h.right
lemma lr : back A l * fwd A r = 0 := back_fwd_disjoint _ _ h.ne
lemma rl : back A r * fwd A l = 0 := h.swap.lr

lemma split [Fintype ι] [Fintype κ] [DecidableEq τ] :
    fwd A l * back A l + fwd A r * back A r = 1 := by
  classical
  apply h.ext_col
  · rw [Matrix.add_mul, Matrix.mul_assoc, h.ll, Matrix.mul_assoc, h.rl]
    simp
  · rw [Matrix.add_mul, Matrix.mul_assoc, h.lr, Matrix.mul_assoc, h.rr]
    simp

end Fork

open Fork
variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F}
variable [Fintype ι] [Fintype κ] [Fintype τ]
  {l : ι → τ} {r : κ → τ} (h : Fork l r)

namespace Dye

def sides (a : Dye S A ι) (b : Dye S A κ) : ∀ i, Dye S A (side ι κ i) :=
  both a b

variable [∀ v, Polished (S.Y v)]

def pair (h : Fork l r) (a : Dye S A ι) (b : Dye S A κ) : Dye S A τ :=
  pack h.divides (sides a b)

lemma pair_left (a : Dye S A ι) (b : Dye S A κ) :
    Part l a (pair h a b) := part_pack h.divides (sides a b) false

lemma pair_right (a : Dye S A ι) (b : Dye S A κ) :
    Part r b (pair h a b) := part_pack h.divides (sides a b) true

lemma eq_pair {a : Dye S A ι} {b : Dye S A κ} {z}
    (p : Part l a z) (q : Part r b z) : z = pair h a b := by
  apply test_eq
  intro k
  rcases h.cover k with e|e
  · exact ⟨_,_,l,a,e,p,pair_left h a b⟩
  · exact ⟨_,_,r,b,e,q,pair_right h a b⟩

@[simp] lemma pair_zero : pair h 0 0 = (0 : Dye S A τ) :=
  (eq_pair h (part_zero _ h.left) (part_zero _ h.right)).symm

lemma pair_mono {a a' : Dye S A ι} {b b' : Dye S A κ} (ha : a ≤ a') (hb : b ≤ b') :
    pair h a b ≤ pair h a' b' := by
  apply test
  intro k
  rcases h.cover k with e|e
  · exact ⟨_,_,l,_,_,e,pair_left h a b,pair_left h a' b',ha⟩
  · exact ⟨_,_,r,_,_,e,pair_right h a b,pair_right h a' b',hb⟩

lemma pair_hue {a a' : Dye S A ι} {b b' : Dye S A κ} {v}
    (ha : a.hue v = a'.hue v) (hb : b.hue v = b'.hue v) :
    (pair h a b).hue v = (pair h a' b').hue v := by
  apply Tile.test_eq
  intro k
  rcases h.cover k with e|e
  · exact ⟨_,_,l,_,e,pair_left h a b v,ha.symm ▸ pair_left h a' b' v⟩
  · exact ⟨_,_,r,_,e,pair_right h a b v,hb.symm ▸ pair_right h a' b' v⟩

end Dye
namespace Chip
open Wire

def sides (x : Chip S A ι) (y : Chip S A κ) : ∀ i, Chip S A (side ι κ i) :=
  both x y

variable [Polished S.X] [Cell.ExactTheory]

lemma pack_finite {D : Type*} [Fintype D] {I : D → Type} [∀ p, Fintype (I p)]
    {e : ∀ p, I p → κ} (he : Divides e) (x : ∀ p, Chip S A (I p)) :
    pack he x = Finset.univ.sup (fun p => map (fwd A (e p)) (x p)) := by
  unfold pack
  apply le_antisymm
  · exact Finset.sup_mono (Finset.subset_univ _)
  apply Finset.sup_le
  intro p _
  cases isEmpty_or_nonempty (I p) with
  | inl _ =>
    rw [Subsingleton.elim (x p) ⊥, (gc _).l_bot]
    exact bot_le
  | inr hp =>
    exact Finset.le_sup (f := fun p => map (fwd A (e p)) (x p))
      ((he.mem_live p).mpr hp)

def pair (h : Fork l r) (x : Chip S A ι) (y : Chip S A κ) : Chip S A τ :=
  pack h.divides (sides x y)

lemma part_pair (x : Chip S A ι) (y : Chip S A κ) (b) :
    Part (ends l r b) (sides x y b) (pair h x y) :=
  part_pack h.divides (sides x y) b

lemma pair_left (x : Chip S A ι) (y : Chip S A κ) :
    Part l x (pair h x y) := part_pair h x y false

lemma pair_right (x : Chip S A ι) (y : Chip S A κ) :
    Part r y (pair h x y) := part_pair h x y true

lemma pair_eq (x : Chip S A ι) (y : Chip S A κ) :
    pair h x y = map (fwd A l) x ⊔ map (fwd A r) y := by
  rw [pair, pack_finite, show Finset.univ = {false,true} by decide, Finset.sup_insert,
    Finset.sup_singleton]
  rfl

lemma pair_bot (x : Chip S A ι) : pair h x ⊥ = map (fwd A l) x := by
  rw [pair_eq,(gc _).l_bot,sup_bot_eq]

lemma mass_pair (x : Chip S A ι) (y : Chip S A κ) :
    (pair h x y).mass = x.mass + y.mass := by
  rw [mass_pack h.divides (sides x y) _ (part_pair h x y),
    finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]
  rfl

include h in
lemma mass_axis (x : Chip S A ι) : (map (fwd A l) x).mass = x.mass := by
  rw [← pair_bot h, mass_pair, mass_bot, add_zero]

lemma reg_pair (x : Chip S A ι) (y : Chip S A κ) :
    (pair h x y).Reg ↔ x.Reg ∧ y.Reg :=
  (reg_pack h.divides (sides x y) _ (part_pair h x y)).trans Bool.forall_bool

lemma deg_pair [∀ v, Polished (S.Y v)] (a : Dye S A ι) (b : Dye S A κ)
    {x : Chip S A ι} {y : Chip S A κ} (hx : x.Reg) (hy : y.Reg) :
    deg (Dye.pair h a b) (pair h x y) = deg a x + deg b y := by
  rw [deg_pack h.divides (sides x y) _ (part_pair h x y) (Dye.sides a b) (Dye.pair h a b)
    (Dye.part_pack h.divides (Dye.sides a b)) ((reg_pair h x y).mpr ⟨hx,hy⟩),
    finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]
  rfl

end Chip
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingFork

/- C03.Casting.Shape -/
noncomputable section FromC03CastingShape

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

structure Loom where
  P : Type
  ν : P → ℝ
  S : Stage ν
  g : Grading S.F
  [pol : Polished S.X]
  [loc : ∀ v, Polished (S.Y v)]
  robust : Robust S
  trimmed : S.Trimmed

instance loomPolished (c : Loom) : Polished c.S.X := c.pol
instance loomLocal (c : Loom) (v) : Polished (c.S.Y v) := c.loc v

structure Shape (c : Loom) where
  keys : Set (List ℕ × c.g.G)
  fin : keys.Finite
  parse : ∀ x ∈ keys, ∀ y ∈ keys, ∀ l m, x.1 ++ l = y.1 ++ m → x = y

variable {c : Loom} {a b d : c.g.G}

namespace Shape

lemma ext {x y : Shape c} (e : x.keys = y.keys) : x = y := by
  cases x
  cases y
  simp only [Shape.mk.injEq]
  exact e

variable (X Y Z : Shape c)

structure Slot (X : Shape c) (a : c.g.G) : Type where
  val : List ℕ
  mem : (val, a) ∈ X.keys

lemma Slot.ext {T : Shape c} {u v : T.Slot a} (e : u.val = v.val) : u = v := by
  cases u
  cases v
  simp only [Slot.mk.injEq]
  exact e

lemma Slot.ext_iff {T : Shape c} {u v : T.Slot a} : u = v ↔ u.val = v.val :=
  ⟨congrArg Slot.val, Slot.ext⟩

instance (a) : DecidableEq (X.Slot a) :=
  fun _ _ => decidable_of_iff _ (Slot.ext_iff.symm)

instance (a) : Fintype (X.Slot a) :=
  have : Finite X.keys := X.fin
  have : Finite (X.Slot a) :=
    Finite.of_injective (fun i => (⟨(i.val,a),i.mem⟩ : X.keys)) (fun _ _ e =>
      Slot.ext (congrArg (fun k : X.keys => k.val.1) e))
  Fintype.ofFinite _

def live : Finset c.g.G := (X.fin.image Prod.snd).toFinset

lemma mem_live (a) : a ∈ X.live ↔ Nonempty (X.Slot a) := by
  rw [live,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨⟨l,g⟩,h,rfl⟩
    exact ⟨l,h⟩
  · rintro ⟨i⟩
    exact ⟨_,i.mem,rfl⟩

lemma live_slot (a : X.live) : Nonempty (X.Slot a) :=
  (X.mem_live a).mp a.2

def castSlot {X Y : Shape c} (h : X = Y) (a) : X.Slot a ≃ Y.Slot a :=
  Equiv.cast (congrArg (Slot · a) h)

@[simp] lemma cast_rfl (a) : castSlot (rfl : X = X) a = .refl _ := rfl

@[simp] lemma cast_val {X Y : Shape c} (h : X = Y) (a) (i : X.Slot a) :
    (castSlot h a i).val = i.val := by subst Y; rfl

instance : Zero (Shape c) :=
  ⟨⟨∅,Set.finite_empty,fun _ h => h.elim⟩⟩

instance (a : c.g.G) : IsEmpty ((0 : Shape c).Slot a) :=
  ⟨fun i => i.mem⟩

def tag (n : ℕ) (x : List ℕ × c.g.G) := (n :: x.1,x.2)

def plus : Shape c where
  keys := tag 0 '' X.keys ∪ tag 1 '' Y.keys
  fin := (X.fin.image _).union (Y.fin.image _)
  parse := by
    rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) l m h
    all_goals simp [tag] at h
    · rw [X.parse x hx y hy l m h]
    · rw [Y.parse x hx y hy l m h]

def inl (a) (i : X.Slot a) : (X.plus Y).Slot a :=
  ⟨0 :: i.val,.inl ⟨_,i.mem,rfl⟩⟩

def inr (a) (i : Y.Slot a) : (X.plus Y).Slot a :=
  ⟨1 :: i.val,.inr ⟨_,i.mem,rfl⟩⟩

lemma fork (a) : Fork (X.inl Y a) (X.inr Y a) where
  left _ _ e := Slot.ext (List.cons.inj (congrArg Slot.val e)).2
  right _ _ e := Slot.ext (List.cons.inj (congrArg Slot.val e)).2
  ne i j e := Nat.zero_ne_one (List.cons.inj (congrArg Slot.val e)).1
  cover := by
    rintro ⟨w,⟨⟨v,g⟩,h,e⟩|⟨⟨v,g⟩,h,e⟩⟩
    · cases e; exact .inl ⟨⟨v,h⟩,rfl⟩
    · cases e; exact .inr ⟨⟨v,h⟩,rfl⟩

def dot (a : c.g.G) : Shape c :=
  ⟨{([],a)},Set.finite_singleton _,fun _ hx _ hy _ _ _ =>
    (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm⟩

def spot (a : c.g.G) : (dot a).Slot a := ⟨[],rfl⟩

lemma slot_dot (i : (dot a).Slot b) : b = a :=
  congrArg Prod.snd (Set.mem_singleton_iff.mp i.mem)

lemma spot_eq (i : (dot a).Slot a) : spot a = i :=
  Slot.ext (congrArg Prod.fst (Set.mem_singleton_iff.mp i.mem)).symm

def catKey (x y : List ℕ × c.g.G) := (x.1 ++ y.1,x.2 * y.2)

def tensor : Shape c where
  keys := Set.image2 catKey X.keys Y.keys
  fin := X.fin.image2 catKey Y.fin
  parse := by
    rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨s,hs,t,ht,rfl⟩ l m e
    simp only [catKey,List.append_assoc] at e
    obtain rfl := X.parse _ hx _ hs _ _ e
    rw [Y.parse _ hy _ ht _ _ (List.append_cancel_left e)]

instance : Mul (Shape c) := ⟨tensor⟩
instance : One (Shape c) := ⟨dot 1⟩

lemma keys_one : (1 : Shape c).keys = {([],1)} := rfl
lemma keys_mul : (X * Y).keys = Set.image2 catKey X.keys Y.keys := rfl

instance : Monoid (Shape c) where
  one_mul X := by
    apply Shape.ext
    have e : catKey ([], (1 : c.g.G)) = id := funext fun x => by simp [catKey]
    rw [keys_mul,keys_one,Set.image2_singleton_left,e,Set.image_id]
  mul_one X := by
    apply Shape.ext
    have e : (fun x => catKey x ([], (1 : c.g.G))) = id :=
      funext fun x => by simp [catKey]
    rw [keys_mul,keys_one,Set.image2_singleton_right,e,Set.image_id]
  mul_assoc X Y Z := by
    apply Shape.ext
    simp only [keys_mul]
    exact Set.image2_assoc (by simp [catKey,mul_assoc])

lemma dot_one : dot (1 : c.g.G) = 1 := rfl

lemma dot_mul (h : a * b = d) : dot a * dot b = dot d := by
  subst d
  exact Shape.ext (Set.image2_singleton (f := catKey) (a := ([],a)) (b := ([],b)))

end Shape

abbrev Fib (d : c.g.G) := {p : c.g.G × c.g.G // p.1 * p.2 = d}

namespace Fib

def flip (d : c.g.G) : Fib d ≃ Fib d := by
  let f (p : Fib d) : Fib d := ⟨p.1.swap,(mul_comm ..).trans p.2⟩
  exact ⟨f,f,fun _ => rfl,fun _ => rfl⟩

end Fib

namespace Shape
variable (X Y Z : Shape c)

def cat (h : a * b = d) (p : X.Slot a × Y.Slot b) : (X * Y).Slot d :=
  ⟨p.1.val ++ p.2.val, _, p.1.mem, _, p.2.mem, Prod.ext rfl h⟩

@[simp] lemma cat_val (h : a * b = d) (p) : (X.cat Y h p).val = p.1.val ++ p.2.val := rfl

lemma cat_inj (h : a * b = d) : Function.Injective (X.cat Y h) := by
  rintro ⟨i,j⟩ ⟨k,s⟩ w
  have e : i.val ++ j.val = k.val ++ s.val := congrArg Slot.val w
  obtain rfl : i = k := Slot.ext (congrArg Prod.fst (X.parse _ i.mem _ k.mem _ _ e))
  exact Prod.ext rfl (Slot.ext (List.append_cancel_left e))

lemma cat_cover (k : (X * Y).Slot d) :
    ∃ (a b : c.g.G) (h : a * b = d) (i : X.Slot a) (j : Y.Slot b), X.cat Y h (i,j) = k := by
  obtain ⟨_,⟨x,a⟩,hx,⟨y,b⟩,hy,e⟩ := k
  cases e
  exact ⟨a,b,rfl,⟨x,hx⟩,⟨y,hy⟩,rfl⟩

lemma divides (d) : Divides (fun p : Fib d => X.cat Y p.2) where
  inj p := X.cat_inj Y p.2
  cover k := by
    obtain ⟨a,b,h,i,j,rfl⟩ := X.cat_cover Y k
    exact ⟨⟨⟨a,b⟩,h⟩,(i,j),rfl⟩
  eq := by
    rintro p q ⟨i,j⟩ ⟨s,t⟩ w
    have e : i.val ++ j.val = s.val ++ t.val := congrArg Slot.val w
    have u := X.parse _ i.mem _ s.mem _ _ e
    have ui : i.val = s.val := congrArg Prod.fst u
    rw [ui] at e
    have v := Y.parse _ j.mem _ t.mem [] [] (by simpa using List.append_cancel_left e)
    have z := congrArg Prod.snd v
    exact Subtype.ext (Prod.ext (congrArg Prod.snd u) z)

lemma cast_cat_assoc {s t e : c.g.G} (p : a*b=s) (q : s*d=e) (r : b*d=t) (v : a*t=e)
    (i : X.Slot a) (j k) :
    castSlot (mul_assoc X Y Z) e ((X*Y).cat Z q (X.cat Y p (i,j), k)) =
      X.cat (Y*Z) v (i,Y.cat Z r (j,k)) := by apply Slot.ext; simp

def origin : (1 : Shape c).Slot 1 := spot 1

@[simp] lemma origin_val : (origin (c := c)).val = [] := rfl

lemma cast_cat_one (i : X.Slot a) :
    castSlot (mul_one X) a (X.cat 1 (mul_one a) (i,origin)) = i := by apply Slot.ext; simp

lemma cast_one_cat (i : X.Slot a) :
    castSlot (one_mul X) a ((1 : Shape c).cat X (one_mul a) (origin,i)) = i := by apply Slot.ext; simp

end Shape
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingShape

/- C03.Casting.Weave -/
noncomputable section FromC03CastingWeave

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting.Grading
open Conjectures.Bsd.SeedC03.HeckeWeil.G C02 Wire

variable {F : Frame} (g : Grading F) {a b c d e f : g.G}

lemma rev {M : Type*} [CommMonoid M] {a b c : M} (p : a*b=c) : b*a=c :=
  (mul_comm ..).trans p

def twist (p : a*b=c) : (Frame.Gate _ (g.R c) (g.R c)) :=
  (Frame.seq _ (Frame.inv _ (g.zip p)) (Frame.seq _ (F.swap _ _) (g.zip (rev p))))

lemma eval_parallel (p : a*b=c) (s t ω x y) :
    F.eval (parallel (g.zip p) s t) ω (g.join p x y) =
      g.join p (F.eval s ω x) (F.eval t ω y) := by
  rw [parallel,F.eval_seq,eval_zip_inv,F.eval_seq,F.eval_par,eval_zip]

lemma eval_twist (p : a*b=c) (ω x y) :
    F.eval (g.twist p) ω (g.join p x y) = g.join (rev p) y x := by
  rw [twist,F.eval_seq,eval_zip_inv,F.eval_seq,F.eval_swap,eval_zip]

lemma twist_twist (p : a*b=c) :
    (Frame.seq _ (g.twist p) (g.twist (rev p))) = F.id (g.R c) := by
  apply F.faithful
  intro ω
  rw [g.forall_join p]
  intro x y
  rw [F.eval_seq,eval_twist,eval_twist,F.eval_id]

lemma hexagon {k : g.G} (p : a*b=d) (q : d*c=f) (r : b*c=e) (s : a*e=f)
    (u : a*c=k) (v : k*b=f) :
    g.twist q = (Frame.seq _ (parallel (g.zip s) (F.id _) (g.twist r))
      (parallel (g.zip v) (g.twist u) (F.id _))) := by
  apply F.faithful
  intro ω
  rw [g.forall_join q,g.forall_join p]
  intro x y z
  rw [eval_twist,F.eval_seq,join_assoc g p q r s,eval_parallel,F.eval_id,
    eval_twist,← join_assoc g u v (rev r) s,
    eval_parallel,eval_twist,F.eval_id,join_assoc g (rev u) v p (rev q)]

lemma parallel_assoc (p : a*b=d) (q : d*c=f) (r : b*c=e) (s : a*e=f)
    (x y z) :
    parallel (g.zip q) (parallel (g.zip p) x y) z =
      parallel (g.zip s) x (parallel (g.zip r) y z) := by
  apply F.faithful
  intro ω
  rw [g.forall_join q,g.forall_join p]
  intro i j k
  rw [eval_parallel,eval_parallel,join_assoc g p q r s,join_assoc g p q r s,
    eval_parallel,eval_parallel]

lemma twist_nat (p : a*b=c) (x y) :
    (Frame.seq _ (parallel (g.zip p) x y) (g.twist p)) =
      (Frame.seq _ (g.twist p) (parallel (g.zip (rev p)) y x)) := by
  apply F.faithful
  intro ω
  rw [g.forall_join p]
  intro i j
  rw [F.eval_seq,eval_parallel,eval_twist,F.eval_seq,eval_twist,eval_parallel]

lemma par_right (x y) : parallel (g.zip (mul_one a)) x y = x := by
  apply F.faithful
  intro ω
  rw [g.forall_join (mul_one a)]
  intro i j
  rw [eval_parallel,join_one,join_one]

lemma par_left (x y) : parallel (g.zip (one_mul a)) x y = y := by
  apply F.faithful
  intro ω
  rw [g.forall_join (one_mul a)]
  intro i j
  rw [eval_parallel,one_join,one_join]

lemma pair_right (x) : pair (g.zip (mul_one a)) x 1 = x := by
  rw [pair_one]
  induction x using Wire.induction with
  | gate => rw [left_bead,par_right]
  | add _ _ h k => rw [map_add,h,k]
  | smul _ _ h => rw [map_smul,h]

lemma pair_left (x) : pair (g.zip (one_mul a)) 1 x = x := by
  rw [one_pair]
  induction x using Wire.induction with
  | gate => rw [right_bead,par_left]
  | add _ _ h k => rw [map_add,h,k]
  | smul _ _ h => rw [map_smul,h]

lemma pair_twist (p : a*b=c) (x y) :
    bead (g.twist p) * pair (g.zip p) x y =
      pair (g.zip (rev p)) y x * bead (g.twist p) := by
  induction x using Wire.induction with
  | add _ _ h k => simp [mul_add,add_mul,h,k]
  | smul _ _ h => simp [h]
  | gate =>
    induction y using Wire.induction with
    | add _ _ h k => simp [mul_add,add_mul,h,k]
    | smul _ _ h => simp [h]
    | gate => rw [pair_bead,pair_bead,← bead_seq,← bead_seq,twist_nat]

lemma pair_assoc (p : a*b=d) (q : d*c=f) (r : b*c=e) (s : a*e=f)
    (x y z) :
    pair (g.zip q) (pair (g.zip p) x y) z =
      pair (g.zip s) x (pair (g.zip r) y z) := by
  induction x using Wire.induction with
  | add _ _ h k => simp [h,k]
  | smul _ _ h => simp [h]
  | gate =>
    induction y using Wire.induction with
    | add _ _ h k => simp [h,k]
    | smul _ _ h => simp [h]
    | gate =>
      induction z using Wire.induction with
      | add _ _ h k => simp only [map_add,h,k]
      | smul _ _ h => simp only [map_smul,h]
      | gate => simp [parallel_assoc g p q r s]

end Conjectures.Bsd.BookModel.C03.Casting.Grading

end
end
end FromC03CastingWeave

/- C03.Casting.Sends -/
noncomputable section FromC03CastingSends

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Wire
open Conjectures.Bsd.SeedC03.HeckeWeil.G

variable {F : Frame} {A B C : F} {ι κ τ υ : Type}

structure Sends (m : Wire A ι κ) (i : ι) (j : κ) (x : Entry A) : Prop where
  main : m j i = x
  off (k) : k ≠ j → m k i = 0

lemma sends_iff [DecidableEq κ] (m : Wire A ι κ) (i j x) :
    Sends m i j x ↔ ∀ k, m k i = if k = j then x else 0 := by
  constructor
  · intro h k
    split
    · subst k; exact h.main
    · exact h.off _ ‹_›
  · exact fun h => ⟨by simp [h],fun k e => by simp [h,e]⟩

namespace Sends
variable {m : Wire A ι κ} {i : ι} {j : κ} {x : Entry A}

lemma one [DecidableEq ι] (i : ι) : Sends (A := A) 1 i i 1 :=
  (sends_iff ..).mpr fun _ => Matrix.one_apply ..

lemma line (e : ι → κ) (g : ι → ((Frame.Gate _ A A))) (i : ι) :
    Sends (line e g) i (e i) (bead (g i)) := by
  classical
  exact (sends_iff ..).mpr fun _ => line_apply ..

lemma fwd (e : ι → κ) (i : ι) : Sends (fwd A e) i (e i) 1 := by
  classical
  exact (sends_iff ..).mpr fun _ => fwd_apply ..

lemma mul_apply [Fintype κ] (h : Sends m i j x) (n : Wire A κ τ) (k) :
    (n * m) k i = n k j * x := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j,h.main]
  · intro a _ ne; rw [h.off a ne,mul_zero]
  · simp

lemma mul [Fintype κ] {n : Wire A κ τ} {k y} (g : Sends n j k y) (h : Sends m i j x) :
    Sends (n * m) i k (y * x) where
  main := by rw [h.mul_apply,g.main]
  off _ ne := by rw [h.mul_apply,g.off _ ne,zero_mul]

lemma tensor (z : (Frame.Gate _ (Frame.box _ A B) C)) (h : Sends m i j x) {n : Wire B τ υ} {a b y}
    (k : Sends n a b y) :
    Sends (tensor z m n) (i,a) (j,b) (pair z x y) where
  main := by rw [tensor_apply,h.main,k.main]
  off := by
    rintro ⟨j',b'⟩ ne
    rw [tensor_apply]
    by_cases e : j' = j
    · rw [k.off b' (fun w => ne (Prod.ext e w)),map_zero]
    · simp [h.off j' e]

lemma same (h : Sends m i j x) {n} (k : Sends n i j x) (a) :
    m a i = n a i := by
  classical
  rw [(sends_iff ..).mp h,(sends_iff ..).mp k]

end Sends

lemma Section.sends [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
    {e : ι → τ} {f : κ → υ} {m : Wire A ι κ} {n}
    (s : Section e f m n) {i j x} (h : Sends m i j x) :
    Sends n (e i) (f j) x where
  main := by
    classical
    rw [s.column,h.mul_apply,fwd_apply,ite_eq_left rfl,one_mul]
  off a ne := by
    classical
    rw [s.column,h.mul_apply,fwd_apply,ite_eq_right ne,zero_mul]

end Conjectures.Bsd.BookModel.C02.Wire

end
end
end FromC03CastingSends

/- C03.Casting.Ribbon -/
noncomputable section FromC03CastingRibbon

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

def Ribbon (X Y : Shape c) :=
  (a : c.g.G) → Wire (c.g.R a) (X.Slot a) (Y.Slot a)

namespace Ribbon

def mk (u : (a : c.g.G) → Wire (c.g.R a) (X.Slot a) (Y.Slot a)) : Ribbon X Y := u

lemma ext {u v : Ribbon X Y} (h : ∀ a, u a = v a) : u = v :=
  congrArg mk (funext h)

instance : AddCommGroup (Ribbon X Y) :=
  inferInstanceAs (AddCommGroup ((a : c.g.G) → Wire (c.g.R a) (X.Slot a) (Y.Slot a)))

def comp (u : Ribbon Y Z) (v : Ribbon X Y) : Ribbon X Z :=
  mk fun a => u a * v a

def unit (X : Shape c) : Ribbon X X := mk fun _ => 1

def scal (X : Shape c) (q : ℚ) : Ribbon X X := mk fun _ => q • 1

def cast (h : X = Y) : Ribbon X Y :=
  mk fun a => Wire.fwd _ (Shape.castSlot h a)

lemma cast_rfl : cast (rfl : X = X) = unit X := ext fun _ => Wire.fwd_id

lemma comp_apply (u : Ribbon Y Z) (v : Ribbon X Y) (a) : comp u v a = u a * v a := rfl

lemma unit_apply (X : Shape c) (a) : unit X a = 1 := rfl
lemma zero_apply (a) : (0 : Ribbon X Y) a = 0 := rfl
lemma add_apply (u v : Ribbon X Y) (a) : (u + v) a = u a + v a := rfl
lemma cast_apply (h : X = Y) (a) : cast h a = Wire.fwd _ (Shape.castSlot h a) := rfl
lemma scal_apply (X : Shape c) (q : ℚ) (a) : scal X q a = q • 1 := rfl

lemma unit_comp (u : Ribbon X Y) : comp (unit Y) u = u := ext fun _ => Matrix.one_mul _
lemma comp_unit (u : Ribbon X Y) : comp u (unit X) = u := ext fun _ => Matrix.mul_one _

variable {X' Y' Z' : Shape c}

open Wire

def tensor (u : Ribbon X X') (v : Ribbon Y Y') : Ribbon (X*Y) (X'*Y') :=
  mk fun d => (exists_sections (X.divides Y d) (X'.divides Y' d)
    (fun p => Wire.tensor (c.g.zip p.2) (u _) (v _))).choose

lemma sec (u : Ribbon X X') (v : Ribbon Y Y') (p : a*b=d) :
    Section (X.cat Y p) (X'.cat Y' p) (Wire.tensor (c.g.zip p) (u a) (v b)) (tensor u v d) :=
  (exists_sections (X.divides Y d) (X'.divides Y' d)
    (fun p => Wire.tensor (c.g.zip p.2) (u _) (v _))).choose_spec ⟨(a,b),p⟩

lemma tensor_eq (u : Ribbon X X') (v : Ribbon Y Y') (w : Ribbon (X*Y) (X'*Y'))
    (h : ∀ a b d (p : a*b=d),
      Section (X.cat Y p) (X'.cat Y' p) (Wire.tensor (c.g.zip p) (u a) (v b)) (w d)) :
    tensor u v = w :=
  ext fun d => eq_of_cover (X.divides Y d) _ _ (fun p =>
    (sec u v p.2).col.trans (h _ _ _ p.2).col.symm)

lemma tensor_unit (X Y : Shape c) : tensor (unit X) (unit Y) = unit (X*Y) := by
  apply tensor_eq
  intro a b d p
  simp only [unit_apply,tensor_id]
  exact Section.one

lemma tensor_add (u : Ribbon X X') (v w : Ribbon Y Y') :
    tensor u (v+w) = tensor u v + tensor u w := by
  apply tensor_eq
  intro a b d p
  have e : Wire.tensor (c.g.zip p) (u a) ((v+w) b) =
      Wire.tensor (c.g.zip p) (u a) (v b) + Wire.tensor (c.g.zip p) (u a) (w b) := by
    ext j i : 1
    simp [add_apply,tensor_apply]
  rw [e]
  exact (sec u v p).add (sec u w p)

lemma tensor_comp (u : Ribbon X Y) (v : Ribbon Y Z)
    (u' : Ribbon X' Y') (v' : Ribbon Y' Z') :
    tensor (comp v u) (comp v' u') = comp (tensor v v') (tensor u u') := by
  apply tensor_eq
  intro a b d p
  simp only [comp_apply,tensor_mul]
  exact (sec v v' p).mul (sec u u' p)

lemma tensor_entry (u : Ribbon X X') (v : Ribbon Y Y') (p : a*b=d)
    (i j i' j') :
    tensor u v d (X'.cat Y' p (i',j')) (X.cat Y p (i,j)) =
      Wire.pair (c.g.zip p) (u a i' i) (v b j' j) := by
  rw [(sec u v p).column, fwd_mul_at _ (X'.cat_inj Y' p),tensor_apply]

lemma cast_sq {u : Ribbon X X'} {v : Ribbon Y Y'} (p : X = Y) (q : X' = Y')
    (e : ∀ a j i, u a ((Shape.castSlot q a).symm j) ((Shape.castSlot p a).symm i) = v a j i) :
    comp (cast q) u = comp v (cast p) := by
  subst Y Y'
  rw [cast_rfl,cast_rfl,unit_comp,comp_unit]
  exact ext fun a => Matrix.ext (e a)

lemma tensor_one (u : Ribbon X Y) :
    comp (cast (mul_one Y)) (tensor u (unit 1)) = comp u (cast (mul_one X)) := by
  apply cast_sq
  intro a j i
  rw [← ((Equiv.eq_symm_apply _).mpr (X.cast_cat_one i)),
    ← ((Equiv.eq_symm_apply _).mpr (Y.cast_cat_one j)),tensor_entry,unit_apply,
    Matrix.one_apply_eq,c.g.pair_right]

lemma one_tensor (u : Ribbon X Y) :
    comp (cast (one_mul Y)) (tensor (unit 1) u) = comp u (cast (one_mul X)) := by
  apply cast_sq
  intro a j i
  rw [← ((Equiv.eq_symm_apply _).mpr (X.cast_one_cat i)),
    ← ((Equiv.eq_symm_apply _).mpr (Y.cast_one_cat j)),tensor_entry,unit_apply,
    Matrix.one_apply_eq,c.g.pair_left]

lemma sec_assoc (X Y Z : Shape c)
    {e f g : c.g.G} (p : a*b=e) (q : e*d=g) (r : b*d=f) (s : a*f=g) :
    Section
      (fun i => (X*Y).cat Z q (Prod.map (X.cat Y p) id i))
      (fun j => X.cat (Y*Z) s (Prod.map id (Y.cat Z r) j))
      (fwd (c.g.R g) (Equiv.prodAssoc ..))
      (cast (mul_assoc X Y Z) g) :=
  section_fwd _ (Shape.castSlot (mul_assoc X Y Z) g)
    fun _ => X.cast_cat_assoc Y Z p q r s _ _ _

lemma tensor_assoc (u : Ribbon X X') (v : Ribbon Y Y') (w : Ribbon Z Z') :
    comp (cast (mul_assoc X' Y' Z')) (tensor (tensor u v) w) =
      comp (tensor u (tensor v w)) (cast (mul_assoc X Y Z)) := by
  apply ext
  intro g
  ext j k : 1
  obtain ⟨e,d,q,x,h,rfl⟩ := (X*Y).cat_cover Z k
  obtain ⟨a,b,p,i,t,rfl⟩ := X.cat_cover Y x
  have r : b*d=b*d := rfl
  have s : a*(b*d)=g := by rw [← mul_assoc,p,q]
  have lhs := (sec_assoc X' Y' Z' p q r s).mul
    (((sec u v p).tensor (c.g.zip q) (Section.refl (w d))).trans (sec _ w q))
  have rhs := (((Section.refl (u a)).tensor (c.g.zip s) (sec v w r)).trans
    (sec u _ s)).mul (sec_assoc X Y Z p q r s)
  have link : Section (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
      (Wire.tensor (c.g.zip q) (Wire.tensor (c.g.zip p) (u a) (v b)) (w d))
      (Wire.tensor (c.g.zip s) (u a) (Wire.tensor (c.g.zip r) (v b) (w d))) :=
    (section_equiv ..).mpr (fun _ _ => (c.g.pair_assoc p q r s _ _ _).symm)
  rw [link.col] at rhs
  exact lhs.test rhs ((i,t),h) j

lemma tensor_sends {u : Ribbon X X'} {v : Ribbon Y Y'} (p : a*b=d)
    {i j i' j' x y} (h : Sends (u a) i i' x) (k : Sends (v b) j j' y) :
    Sends (tensor u v d) (X.cat Y p (i,j)) (X'.cat Y' p (i',j'))
      (Wire.pair (c.g.zip p) x y) :=
  (sec u v p).sends (h.tensor _ k)

end Ribbon
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingRibbon
