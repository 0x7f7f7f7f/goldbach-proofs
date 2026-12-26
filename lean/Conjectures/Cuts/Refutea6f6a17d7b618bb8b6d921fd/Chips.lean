import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.PowerZip
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StageFee
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Tile

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.Casting.Grading -/
noncomputable section FromC03CastingGrading

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting

open Conjectures.Bsd.SeedC03.HeckeWeil.G

structure Grading (F : Frame) where
  G : Type 1
  [comm : CommMonoid G]
  weight : G → ℝ
  weight_pos (a) : 0 < weight a
  weight_one : weight 1 = 1
  weight_mul (a b) : weight (a * b) = weight a * weight b
  R : G → F
  start : (Frame.Gate _ F.unit (R 1))
  zip {a b c} : a * b = c → ((Frame.Gate _ (Frame.box _ (R a) (R b)) (R c)))
  zip_one (a) : (Frame.seq _ (Frame.par _ (F.id (R a)) start) (zip (mul_one a))) = F.unitor (R a)
  one_zip (a) :
    (Frame.seq _ (Frame.par _ start (F.id (R a))) (zip (one_mul a))) =
      (Frame.seq _ (F.swap F.unit (R a)) (F.unitor _))
  zip_assoc {a b c d e f} (p : a * b = d) (q : d * c = f) (r : b * c = e) (s : a * e = f) :
    (Frame.seq _ (Frame.par _ (zip p) (F.id (R c))) (zip q)) =
      (Frame.seq _ (F.assoc (R a) (R b) (R c)) (Frame.seq _ (Frame.par _ (F.id (R a)) (zip r)) (zip s)))
  letter (A : F) : ∃ a, weight a = 1 ∧ Nonempty ((Frame.Gate _ A (R a)))
  scale (t : ℝ) : 0 < t → ∃ a b, a * b = 1 ∧ weight a = t

instance gradeComm {F : Frame} (d : Grading F) : CommMonoid d.G := d.comm

namespace Grading

variable {F : Frame} (g : Grading F)

structure Powers (A : F) where
  a : ℕ → g.G
  one : a 0 = 1
  mul (n m k) : n + m = k → a n * a m = a k
  weight (n) : g.weight (a n) = 1
  gate (n) : (Frame.Gate _ (powReg A n) (g.R (a n)))
  glue (n m k) (e : n + m = k) :
    (Frame.seq _ (Frame.par _ (gate n) (gate m)) (g.zip (mul n m k e))) = (Frame.seq _ (powGlue A n m k e) (gate k))

variable {a b c : g.G}

def join (p : a * b = c) {ω} (x : F.L (g.R a) ω) (y : F.L (g.R b) ω) :=
  F.eval (g.zip p) ω (F.pack (x,y))

lemma forall_join (p : a * b = c) {ω} (P : F.L (g.R c) ω → Prop) :
    (∀ z, P z) ↔ ∀ x y, P (g.join p x y) := by
  erw [(F.eval (g.zip p) ω).surjective.forall, Frame.forall_pack]
  rfl

lemma eval_zip (p : a * b = c) (ω x y) :
    F.eval (g.zip p) ω (F.pack (x,y)) = g.join p x y := rfl

lemma eval_zip_inv (p : a * b = c) (ω x y) :
    F.eval (Frame.inv _ (g.zip p)) ω (g.join p x y) = F.pack (x,y) :=
  Frame.eval_inv_of _ rfl

lemma join_assoc {d e f} (p : a * b = d) (q : d * c = f) (r : b * c = e) (s : a * e = f)
    {ω} (x : F.L (g.R a) ω) (y z) :
    g.join q (g.join p x y) z = g.join s x (g.join r y z) := by
  simpa [g.eval_zip] using
    congrArg (fun h => F.eval h ω (F.pack (F.pack (x,y),z))) (g.zip_assoc p q r s)

lemma join_one {ω} (x : F.L (g.R a) ω) (u) : g.join (mul_one a) x u = x := by
  obtain ⟨y, rfl⟩ := (F.eval g.start ω).surjective u
  simpa [g.eval_zip] using congrArg (fun h => F.eval h ω (F.pack (x,y))) (g.zip_one a)

lemma one_join {ω} (x : F.L (g.R a) ω) (u) : g.join (one_mul a) u x = x := by
  obtain ⟨y, rfl⟩ := (F.eval g.start ω).surjective u
  simpa [g.eval_zip] using congrArg (fun h => F.eval h ω (F.pack (y,x))) (g.one_zip a)

private def iter (a : g.G) : ℕ → g.G
  | 0 => 1
  | n+1 => a * iter a n

private lemma iter_mul (a : g.G) (n m k) (e : n + m = k) :
    g.iter a n * g.iter a m = g.iter a k := by
  subst k
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, mul_assoc, ih, Nat.succ_add, iter]

private def path {A} (h : (Frame.Gate _ A (g.R a))) : (n : ℕ) → ((Frame.Gate _ (powReg A n) (g.R (g.iter a n))))
  | 0 => g.start
  | n+1 => (Frame.seq _ (Frame.par _ h (path h n)) (g.zip (show a * g.iter a n = g.iter a (n+1) from rfl)))

private lemma path_succ {A} (h : (Frame.Gate _ A (g.R a))) (n ω x y) :
    F.eval (g.path h (n+1)) ω (F.pack (x,y)) =
      g.join (c := g.iter a (n+1)) (a := a) (b := g.iter a n) rfl
        (F.eval h ω x) (F.eval (g.path h n) ω y) := by
  erw [path, F.eval_seq, F.eval_par, g.eval_zip]

private lemma path_glue {A} (h : (Frame.Gate _ A (g.R a))) (n m k) (e : n + m = k) (ω x y) :
    F.eval (g.path h k) ω (F.eval (powGlue A n m k e) ω (F.pack (x,y))) =
      g.join (g.iter_mul a n m k e)
        (F.eval (g.path h n) ω x) (F.eval (g.path h m) ω y) := by
  induction n generalizing k with
  | zero =>
    cases show k = m by omega
    erw [powGlue_zero, F.eval_seq]
    simp only [powReg, Frame.eval_swap, Frame.eval_unitor]
    exact (g.one_join ..).symm
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have e' : n + m = k := by omega
      change F.L ((Frame.box _ A (powReg A n))) ω at x
      obtain ⟨⟨u,v⟩, rfl⟩ := F.pack.surjective x
      rw [powGlue_succ, F.eval_seq]
      erw [ F.eval_assoc, F.eval_par, F.eval_id, path_succ,
        ih k e', path_succ]
      exact (g.join_assoc ..).symm

theorem powers (A : F) : Nonempty (g.Powers A) := by
  obtain ⟨d, wd, h⟩ := g.letter A
  obtain ⟨h⟩ := h
  refine ⟨g.iter d, rfl, g.iter_mul d, ?_, g.path h, ?_⟩
  · intro n
    induction n with
    | zero => exact g.weight_one
    | succ n ih => rw [iter, g.weight_mul, wd, ih, mul_one]
  · intro n m k e
    refine F.faithful fun ω => ?_
    erw [Frame.forall_pack]
    intro x y
    erw [F.eval_seq, F.eval_par, F.eval_seq, g.path_glue]
    rfl

end Grading

end Conjectures.Bsd.BookModel.C03.Casting
end
end

noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting.Grading
open Conjectures.Bsd.SeedC03.HeckeWeil.G
open scoped Classical

variable {F : Frame} {ω : F.Ω}

def reg : List F → F
  | [] => F.unit
  | a :: l => (Frame.box _ a (reg l))

def atLetter {a : F} (x : F.L a ω) (b : F) : List (F.L b ω) :=
  if h : a = b then [h ▸ x] else []

def read : ∀ (l : List F), F.L (reg l) ω → ∀ b : F, List (F.L b ω)
  | [], _, _ => []
  | a :: l, z, b =>
    let p : F.L a ω × F.L (reg l) ω := F.pack.symm z
    atLetter p.1 b ++ read l p.2 b

lemma read_nil (z : F.L (reg []) ω) (b) : read [] z b = [] := rfl

lemma read_cons (a : F) (l) (x : F.L a ω) (y : F.L (reg l) ω) (b) :
    read (a :: l) (F.pack (x,y)) b = atLetter x b ++ read l y b := by
  erw [read, Equiv.symm_apply_apply]

lemma read_inj (l : List F) (u v : F.L (reg l) ω)
    (h : ∀ b, read l u b = read l v b) : u = v := by
  induction l with
  | nil =>
    exact @Subsingleton.elim (F.L F.unit ω) _ u v
  | cons a l ih =>
    change F.L ((Frame.box _ a (reg l))) ω at u v
    obtain ⟨⟨x,y⟩, rfl⟩ := F.pack.surjective u
    obtain ⟨⟨z,w⟩, rfl⟩ := F.pack.surjective v
    simp only [read_cons] at h
    have e := h a
    simp only [atLetter, ↓reduceDIte, List.singleton_append, List.cons.injEq] at e
    cases e.1
    have yw : y = w := ih y w fun b => List.append_cancel_left (h b)
    erw [yw]

def Clean (l m : List F) :=
  ∃ g : (Frame.Gate _ (reg l) (reg m)), ∀ (i : F.Ω) (x : F.L (reg l) i) b,
    read m (F.eval g i x) b = read l x b

lemma clean_refl (l : List F) : Clean l l := ⟨F.id _, by simp⟩

lemma clean_swap (a c : F) (l : List F) : Clean (a :: c :: l) (c :: a :: l) := by
  by_cases e : a = c
  · subst c; apply clean_refl
  refine ⟨(Frame.seq _ (Frame.inv _ ((F.assoc a c (reg l))))
    (Frame.seq _ (Frame.par _ (F.swap a c) (F.id (reg l))) (F.assoc c a (reg l)))), ?_⟩
  intro i z b
  change F.L ((Frame.box _ a (Frame.box _ c (reg l)))) i at z
  obtain ⟨⟨x,v⟩, rfl⟩ := F.pack.surjective z
  obtain ⟨⟨y,w⟩, rfl⟩ := F.pack.surjective v
  erw [F.eval_seq, Frame.eval_inv_assoc, F.eval_seq, F.eval_par, F.eval_swap, F.eval_id,
    F.eval_assoc, read_cons, read_cons, read_cons, read_cons]
  by_cases ha : a = b
  · have : c ≠ b := ha ▸ Ne.symm e
    erw [show atLetter y b = [] by simp [atLetter, this], List.nil_append, List.nil_append]
  · rw [show atLetter x b = [] by simp [atLetter, ha], List.nil_append, List.nil_append]

lemma clean_perm {l m : List F} (e : l.Perm m) : Clean l m := by
  induction e with
  | nil => apply clean_refl
  | @cons a l m _ ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨(Frame.par _ (F.id a) g), ?_⟩
    intro i z b
    change F.L ((Frame.box _ a (reg l))) i at z
    obtain ⟨⟨x,y⟩, rfl⟩ := F.pack.surjective z
    erw [F.eval_par, F.eval_id, read_cons, read_cons, hg]
  | swap => apply clean_swap
  | trans _ _ ih ik =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨h, hh⟩ := ik
    exact ⟨(Frame.seq _ g h), by intros; rw [F.eval_seq, hh, hg]⟩

def Merge (l m n : List F) (g : (Frame.Gate _ (Frame.box _ (reg l) (reg m)) (reg n))) :=
  ∀ (i : F.Ω) (x : F.L (reg l) i) (y : F.L (reg m) i) b,
    read n (F.eval g i (F.pack (x,y))) b = read l x b ++ read m y b

lemma merge_append (l m : List F) : ∃ g, Merge l m (l ++ m) g := by
  induction l with
  | nil =>
    erw [List.nil_append]
    refine ⟨(Frame.seq _ (F.swap _ _) (F.unitor _)), ?_⟩
    intro i x y b
    erw [F.eval_seq, F.eval_swap, F.eval_unitor, read_nil, List.nil_append]
  | cons a l ih =>
    obtain ⟨g, hg⟩ := ih
    erw [List.cons_append]
    refine ⟨(Frame.seq _ (F.assoc a (reg l) (reg m)) (Frame.par _ (F.id a) g)), ?_⟩
    intro i x y b
    change F.L ((Frame.box _ a (reg l))) i at x
    obtain ⟨⟨u,v⟩, rfl⟩ := F.pack.surjective x
    erw [F.eval_seq, F.eval_assoc, F.eval_par, F.eval_id, read_cons, read_cons, hg,
      List.append_assoc]

lemma merge_perm {l m n : List F} (e : (l ++ m).Perm n) : ∃ g, Merge l m n g := by
  obtain ⟨g, hg⟩ := merge_append l m
  obtain ⟨h, hh⟩ := clean_perm e
  exact ⟨(Frame.seq _ g h), by intro i x y b; rw [F.eval_seq, hh, hg]⟩

theorem exists_grading (F : Frame) : Nonempty (Grading F) := by
  let G := Multiplicative (Multiset F) × ℝˣ
  let word (a : G) := a.1.toAdd.toList
  have dec (a : G) : (word a : Multiset F) = a.1.toAdd := Multiset.coe_toList _
  have start : Clean [] (word 1) :=
    clean_perm (Multiset.coe_eq_coe.mp ((dec 1).symm))
  have pair (a b c : G) (h : a * b = c) :
      ∃ g, Merge (word a) (word b) (word c) g := by
    apply merge_perm
    apply Multiset.coe_eq_coe.mp
    erw [← Multiset.coe_add, dec, dec, dec, ← h]
    rfl
  obtain ⟨u, hu⟩ := start
  choose z hz using pair
  refine ⟨{
    G := G
    weight := fun a => |(a.2 : ℝ)|
    weight_pos := fun a => abs_pos.mpr a.2.ne_zero
    weight_one := abs_one
    weight_mul := fun _ _ => abs_mul ..
    R := fun a => reg (word a)
    start := u
    zip := fun h => z _ _ _ h
    zip_one := ?_
    one_zip := ?_
    zip_assoc := ?_
    letter := ?_
    scale := ?_
  }⟩
  · intro a
    apply F.faithful
    intro i
    erw [Frame.forall_pack]
    intro x y
    apply read_inj
    intro k
    erw [F.eval_seq, F.eval_par, hz, F.eval_id, hu, read_nil, List.append_nil, F.eval_unitor]
  · intro a
    apply F.faithful
    intro i
    erw [Frame.forall_pack]
    intro x y
    apply read_inj
    intro k
    erw [F.eval_seq, F.eval_par, hz, F.eval_id, hu, read_nil, List.nil_append,
      F.eval_seq, F.eval_swap, F.eval_unitor]
  · intro a b c d e f p q r s
    apply F.faithful
    intro i
    erw [Frame.forall_pack, Frame.forall_pack]
    intro x y z
    apply read_inj
    intro k
    erw [F.eval_seq, F.eval_par, F.eval_id, hz, hz,
      F.eval_seq, F.eval_assoc, F.eval_seq, F.eval_par, F.eval_id, hz, hz, List.append_assoc]
  · intro A
    let a : G := (Multiplicative.ofAdd (↑[A]), 1)
    obtain ⟨h, -⟩ : Clean [A] (word a) :=
      clean_perm (Multiset.coe_eq_coe.mp (dec a).symm)
    exact ⟨a, abs_one, ⟨(Frame.seq _ (Frame.inv _ (F.unitor A)) h)⟩⟩
  · intro t ht
    let v := Units.mk0 t ht.ne'
    exact ⟨(1,v), (1,v⁻¹), Prod.ext (one_mul _) (mul_inv_cancel v), abs_of_pos ht⟩

end Conjectures.Bsd.BookModel.C03.Casting.Grading

end
end FromC03CastingGrading

/- C03.Casting.Chip -/
noncomputable section FromC03CastingChip

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ}

structure Chip (S : Stage ν) (A : S.F) (ι : Type) [Fintype ι] where
  tile : Tile S.X A ι
  ind (h) : IsInd (tile.row h)

namespace Chip

variable {S : Stage ν} {A : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

lemma ext {x y : Chip S A ι} (e : x.tile = y.tile) : x = y := by
  cases x
  cases y
  simp only [Chip.mk.injEq]
  exact e

lemma tile_injective : Function.Injective (tile : Chip S A ι → _) := fun _ _ => Chip.ext

instance [IsEmpty ι] : Subsingleton (Chip S A ι) :=
  ⟨fun _ _ => Chip.ext (Subsingleton.elim ..)⟩

instance : LE (Chip S A ι) := ⟨fun x y => x.tile ≤ y.tile⟩
instance : LT (Chip S A ι) := ⟨fun x y => x.tile < y.tile⟩
instance : Min (Chip S A ι) :=
  ⟨fun x y => ⟨x.tile ⊓ y.tile, fun h => (x.ind h).inf (y.ind h)⟩⟩
instance : Max (Chip S A ι) :=
  ⟨fun x y => ⟨x.tile ⊔ y.tile, fun h => (x.ind h).sup (y.ind h)⟩⟩

instance : Lattice (Chip S A ι) :=
  Function.Injective.lattice tile tile_injective Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : BoundedOrder (Chip S A ι) where
  bot := ⟨0, fun _ => isInd_zero⟩
  top := ⟨Tile.flat 1, fun _ => isInd_one⟩
  bot_le x h := (x.ind h).1
  le_top x h := (x.ind h).2.1

@[simp] lemma tile_bot : (⊥ : Chip S A ι).tile = 0 := rfl
@[simp] lemma tile_top : (⊤ : Chip S A ι).tile = Tile.flat 1 := rfl
@[simp] lemma tile_sup (x y : Chip S A ι) : (x ⊔ y).tile = x.tile ⊔ y.tile := rfl
@[simp] lemma tile_inf (x y : Chip S A ι) : (x ⊓ y).tile = x.tile ⊓ y.tile := rfl
@[simp] lemma tile_le (x y : Chip S A ι) : x.tile ≤ y.tile ↔ x ≤ y := Iff.rfl

def pane (x : Chip S A ι) (h) : SlotPane S.X A Band.unit (tray ι h) :=
  ⟨x.tile.row h, (x.ind h).cap⟩

lemma pane_injective (h) : Function.Injective (fun x : Chip S A ι => x.pane h) :=
  fun _ _ e => Chip.ext (Tile.ext_row h (congrArg Pane.val e))

lemma pane_bot (h) : (⊥ : Chip S A ι).pane h = ⊥ :=
  Pane.ext anchor_zero.symm

def Clean (x : Chip S A ι) := ∀ h, S.h (x.tile.row h) = 0

lemma clean_top : (⊤ : Chip S A ι).Clean := fun _ => S.h_anchor 1

lemma clean_bot : (⊥ : Chip S A ι).Clean := fun _ => S.h_zero

abbrev Part (e : ι → κ) (x : Chip S A ι) (y : Chip S A κ) :=
  Tile.Part e x.tile y.tile

variable [Polished S.X]

def model (S : Stage ν) [Polished S.X] (A : S.F) :=
  mirror S.X A Band.unit

open scoped Classical in
def read (x : Chip S A ι) : (model S A).Space ι :=
  if h : Nonempty ι then (model S A).read (x.pane h) else ⊥

lemma read_eq (x : Chip S A ι) (h) : x.read = (model S A).read (x.pane h) :=
  dite_eq_left h

lemma read_le (x y : Chip S A ι) : x.read ≤ y.read ↔ x ≤ y := by
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [Subsingleton.elim x y]; simp
  | inr h =>
    rw [read_eq x h, read_eq y h, (model S A).read_le]
    exact ⟨fun k _ => k, fun k => k h⟩

lemma read_injective : Function.Injective (read : Chip S A ι → _) :=
  fun _ _ h => le_antisymm ((read_le ..).mp h.le) ((read_le ..).mp h.ge)

lemma read_bot : (⊥ : Chip S A ι).read = ⊥ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h => rw [read_eq _ h, pane_bot, (model S A).read_bot]

lemma read_top : (⊤ : Chip S A ι).read = ⊤ := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h =>
    rw [read_eq _ h]
    exact (model S A).read_top _

lemma read_inf (x y : Chip S A ι) : (x ⊓ y).read = x.read ⊓ y.read := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h =>
    simp only [fun z => read_eq z h]
    exact (model S A).read_inf (x.pane h) (y.pane h)

lemma read_sup (x y : Chip S A ι) : (x ⊔ y).read = x.read ⊔ y.read := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim ..
  | inr h =>
    simp only [fun z => read_eq z h]
    exact (model S A).read_sup (x.pane h) (y.pane h)

lemma part_iff (e : ι → κ) (x : Chip S A ι) (y : Chip S A κ) :
    Part e x y ↔ (model S A).Slice e x.read y.read := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact iff_of_true (fun h => isEmptyElim h.some) ((model S A).slice_empty ..)
  | inr h =>
    rw [read_eq x h, read_eq y (h.map e)]
    refine Iff.trans ?_ (Row.piece_iff (model S A) _ (x.pane h) (y.pane (h.map e)))
    exact ⟨fun a => a h, fun a _ => a⟩

lemma Part.inf {e : ι → κ} {x x' : Chip S A ι} {y y'}
    (h : Part e x y) (k : Part e x' y') : Part e (x ⊓ x') (y ⊓ y') := by
  rw [part_iff] at *
  rw [read_inf, read_inf]
  exact h.inf k

lemma Part.sup {e : ι → κ} {x x' : Chip S A ι} {y y'}
    (h : Part e x y) (k : Part e x' y') : Part e (x ⊔ x') (y ⊔ y') := by
  rw [part_iff] at *
  rw [read_sup, read_sup]
  exact h.sup k

lemma test {y z : Chip S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : Chip S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x' z ∧ x ≤ x') : y ≤ z := by
  rw [← tile_le]
  apply Tile.test
  intro j
  obtain ⟨_,_,_,x,x',a,b,c,d⟩ := h j
  exact ⟨_,_,_,x.tile,x'.tile,a,b,c,d⟩

lemma test_eq {y z : Chip S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x : Chip S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x z) : y = z := by
  apply tile_injective
  apply Tile.test_eq
  intro j
  obtain ⟨_,_,_,x,a,b,c⟩ := h j
  exact ⟨_,_,_,x.tile,a,b,c⟩

def ofRow (h : Nonempty ι) (x : Row S.X A (tray ι h)) (hx : IsInd x) : Chip S A ι :=
  ⟨⟨fun _ => x, fun _ => ⟨_,_,hx.cap⟩⟩, fun _ => hx⟩

lemma read_ofPane (h : Nonempty ι) (x : SlotPane S.X A Band.unit (tray ι h)) (hx : IsInd x.val) :
    (ofRow h x.val hx).read = (model S A).read x :=
  read_eq (ofRow h x.val hx) h

omit [Polished S.X] in
lemma clean_ofPane (h : Nonempty ι) (x : SlotPane S.X A Band.unit (tray ι h)) (hx : IsInd x.val)
    (c : S.h x.val = 0) : (ofRow h x.val hx).Clean := fun _ => c

variable [Cell.ExactTheory]

theorem exists_map (f : Wire A ι κ) (x : Chip S A ι) :
    ∃ y : Chip S A κ, y.read = x.read.map ((model S A).play f) ∧
      (x.Clean → y.Clean) := by
  rcases isEmpty_or_nonempty κ with h|h
  · exact ⟨⊥, Subsingleton.elim .., fun _ => clean_bot⟩
  rcases isEmpty_or_nonempty ι with k|k
  · exact ⟨⊥, by rw [read_bot, Subsingleton.elim x.read ⊥, Submodule.map_bot],
      fun _ => clean_bot⟩
  let m := model S A
  let y := m.push (I := tray _ k) (J := tray _ h) f (x.pane k)
  have iy : IsInd y.val :=
    (ind_invariant S.X).push m (I := tray _ k) (J := tray _ h) f (x.pane k) (x.ind k)
  refine ⟨ofRow h y.val iy, ?_, fun cx => clean_ofPane h y iy
    ((clean_invariant S _).push m (I := tray _ k) (J := tray _ h) f (x.pane k) (cx k))⟩
  rewrite [read_ofPane h y iy, read_eq _ k]
  exact m.read_push (I := tray _ k) (J := tray _ h) f (x.pane k)

theorem exists_comap (f : Wire A ι κ) (y : Chip S A κ) :
    ∃ x : Chip S A ι, x.read = y.read.comap ((model S A).play f) := by
  rcases isEmpty_or_nonempty ι with k|k
  · exact ⟨⊥, Subsingleton.elim ..⟩
  rcases isEmpty_or_nonempty κ with h|h
  · exact ⟨⊤, by rw [read_top, Subsingleton.elim y.read ⊤, Submodule.comap_top]⟩
  let m := model S A
  let x := m.pull (J := tray _ h) (I := tray _ k) f (y.pane h)
  have ix : IsInd x.val :=
    (ind_invariant S.X).pull m (J := tray _ h) (I := tray _ k) f (y.pane h) (y.ind h)
  refine ⟨ofRow k x.val ix, ?_⟩
  rewrite [read_ofPane k x ix, read_eq _ h]
  exact m.read_pull (J := tray _ h) (I := tray _ k) f (y.pane h)

def map (f : Wire A ι κ) (x : Chip S A ι) := (exists_map f x).choose

def comap (f : Wire A ι κ) (y : Chip S A κ) := (exists_comap f y).choose

lemma read_map (f : Wire A ι κ) (x : Chip S A ι) :
    (map f x).read = x.read.map ((model S A).play f) := (exists_map f x).choose_spec.1

lemma Clean.map {x : Chip S A ι} (cx : x.Clean) (f : Wire A ι κ) :
    (Chip.map f x).Clean := (exists_map f x).choose_spec.2 cx

lemma read_comap (f : Wire A ι κ) (y : Chip S A κ) :
    (comap f y).read = y.read.comap ((model S A).play f) := (exists_comap f y).choose_spec

lemma Part.map {e : ι → κ} {x : Chip S A ι} {y} (p : Part e x y)
    {f : τ → υ} (hf : Function.Injective f)
    {a : Wire A ι τ} {b : Wire A κ υ} (s : Wire.Section e f a b) :
    Part f (map a x) (map b y) := by
  rw [part_iff, read_map, read_map]
  exact ((part_iff ..).mp p).map hf s

lemma pane_map (f : Wire A ι κ) (x : Chip S A ι) (hi : Nonempty ι) (hk : Nonempty κ) :
    (map f x).pane hk = (model S A).push (I := tray _ hi) (J := tray _ hk) f (x.pane hi) := by
  apply (model S A).injective
  rw [(model S A).read_push, ← read_eq, read_map, read_eq x hi]

lemma tile_line (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A A))) (x : Chip S A ι) :
    (map (Wire.line σ g) x).tile = Tile.act σ g x.tile := by
  apply Tile.ext
  funext h
  rw [Tile.row_act]
  have k := h.map σ.symm
  change ((map (Wire.line σ g) x).pane h).val =
    (Web.act _ (Row.deco (I := tray _ k) (J := tray _ h) σ g) ((x.pane k).val))
  rw [pane_map _ x k h]
  exact Row.push_line_val (I := tray _ k) (J := tray _ h) (model S A) σ g (x.pane k)

lemma tile_fwd (σ : ι ≃ κ) (x : Chip S A ι) :
    (map (Wire.fwd A σ) x).tile = Tile.perm σ x.tile :=
  tile_line σ (fun _ => S.F.id A) x

lemma map_mul (g : Wire A κ τ) (f : Wire A ι κ) (x : Chip S A ι) :
    map (g * f) x = map g (map f x) := by
  apply read_injective
  rw [read_map, read_map, read_map, (model S A).play_mul, Submodule.map_comp]

lemma gc (f : Wire A ι κ) : GaloisConnection (map (S := S) f) (comap f) := by
  intro x y
  rw [← read_le, ← read_le, read_map, read_comap, Submodule.map_le_iff_le_comap]

lemma map_one [DecidableEq ι] (x : Chip S A ι) :
    map (1 : Wire A ι ι) x = x := by
  apply read_injective
  rw [read_map, (model S A).play_one, Submodule.map_id]

lemma map_zero (x : Chip S A ι) :
    map (0 : Wire A ι κ) x = ⊥ := by
  apply read_injective
  simp [read_map, read_bot]

lemma map_sub_le (f g : Wire A ι κ) (x : Chip S A ι) :
    map (f - g) x ≤ map f x ⊔ map g x := by
  rw [← read_le, read_sup, read_map, read_map, read_map, map_sub]
  rintro _ ⟨v,hv,rfl⟩
  rw [LinearMap.sub_apply]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨v,hv,rfl⟩)
    (Submodule.mem_sup_right ⟨v,hv,rfl⟩)

variable {D : Type*} {I : D → Type} [∀ p, Fintype (I p)] {e : ∀ p, I p → κ}

def pack (he : Divides e) (x : ∀ p, Chip S A (I p)) : Chip S A κ :=
  he.live.sup (fun p => map (Wire.fwd A (e p)) (x p))

omit [Cell.ExactTheory] in
lemma read_fsup (s : Finset D) (x : D → Chip S A κ) :
    (s.sup x).read = s.sup (fun i => (x i).read) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [read_bot]
  | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, read_sup, ih]

lemma part_pack (he : Divides e) (x : ∀ p, Chip S A (I p)) (p) :
    Part (e p) (x p) (pack he x) := by
  rw [part_iff, pack, read_fsup]
  simp only [read_map]
  exact (model S A).slice_pack he (fun p => (x p).read) p

end Chip
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingChip

/- C03.Casting.Dye -/
noncomputable section FromC03CastingDye

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02 Filter

variable {P : Type} {ν : P → ℝ}

structure Dye (S : Stage ν) (A : S.F) (ι : Type) [Fintype ι] where
  hue (v : P) : Tile (S.Y v) A ι
  rare : ∀ᶠ v in cofinite, hue v = 0

namespace Tile

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] {ι : Type} [Fintype ι]

lemma slide_mono {x y : Tile W A ι} {s t : ℝ} (h : x ≤ y) (k : s ≤ t) :
    x.slide s ≤ y.slide t := fun _ => shift_le_shift (h _) k

lemma flat_mono {s t : ℝ} (k : s ≤ t) : (flat s : Tile W A ι) ≤ flat t :=
  slide_mono (show (0 : Tile W A ι) ≤ 0 from le_rfl) k

@[simp] lemma slide_zero (x : Tile W A ι) : x.slide 0 = x := by
  apply Tile.ext; funext; simp

lemma slide_flat (s t : ℝ) : (flat s : Tile W A ι).slide t = flat (s+t) := by
  apply Tile.ext; funext; rw [row_slide, row_flat, row_flat, shift_anchor]

lemma slide_large (x y : Tile W A ι) :
    ∀ᶠ t in atTop, x ≤ y.slide t := by
  obtain ⟨_,b,_,hx⟩ := x.bounded
  obtain ⟨a,_,hy,_⟩ := y.bounded
  filter_upwards [eventually_ge_atTop (b-a)] with t ht
  have := slide_mono hy ht
  rw [slide_flat, show a+(b-a) = b by ring] at this
  exact hx.trans this

end Tile

namespace Dye

variable {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

lemma ext {x y : Dye S A ι} (e : x.hue = y.hue) : x = y := by
  cases x
  cases y
  simp only [Dye.mk.injEq]
  exact e

instance [IsEmpty ι] : Subsingleton (Dye S A ι) :=
  ⟨fun _ _ => Dye.ext (funext fun _ => Subsingleton.elim ..)⟩

def ref (d : Dye S A ι) (h : Nonempty ι) : S.Ref ((Frame.box _ (S.F.copy (tray _ h)) A)) :=
  fun v => (d.hue v).row h

lemma valid (d : Dye S A ι) (h) : S.Valid (d.ref h) where
  finite := by
    change ∀ᶠ v in cofinite, d.ref h v = 0
    filter_upwards [d.rare] with v hv
    rw [ref, hv, Tile.row_zero]
  cap v := (d.hue v).cap h

instance : PartialOrder (Dye S A ι) where
  le d e := ∀ v, d.hue v ≤ e.hue v
  le_refl _ _ := le_rfl
  le_trans _ _ _ a b v := (a v).trans (b v)
  le_antisymm _ _ a b := Dye.ext (funext fun v => (a v).antisymm (b v))

instance : Zero (Dye S A ι) := ⟨⟨fun _ => 0, by simp⟩⟩

@[simp] lemma hue_zero (v) : (0 : Dye S A ι).hue v = 0 := rfl
@[simp] lemma ref_zero (h) : (0 : Dye S A ι).ref h = 0 := rfl

open scoped Classical in
def single (v : P) (x : Tile (S.Y v) A ι) : Dye S A ι where
  hue := Pi.single v x
  rare := by
    filter_upwards [eventually_cofinite_ne v] with w hw
    simp [hw]

@[simp] lemma hue_single (v : P) (x : Tile (S.Y v) A ι) :
    (single v x).hue v = x := by simp [single]

lemma hue_single_ne {w v : P} (h : w ≠ v) (x : Tile (S.Y v) A ι) :
    (single v x).hue w = 0 :=
  let := Classical.decEq P
  Pi.single_eq_of_ne h _

@[simp] lemma single_zero (v : P) : single v 0 = (0 : Dye S A ι) := by
  classical
  apply Dye.ext
  exact Pi.single_zero _

lemma single_mono {v : P} {x y : Tile (S.Y v) A ι} (h : x ≤ y) :
    single v x ≤ single v y := by
  intro w
  by_cases e : w = v
  · subst w; simpa
  rw [hue_single_ne e, hue_single_ne e]

def act (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A B))) (d : Dye S A ι) : Dye S B κ where
  hue v := Tile.act σ g (d.hue v)
  rare := d.rare.mono fun v h => by simp [h]

lemma hue_act (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A B))) (d : Dye S A ι) (v) :
    (act σ g d).hue v = Tile.act σ g (d.hue v) := rfl

lemma act_seq (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A B))) (e : κ ≃ τ) (f : κ → ((Frame.Gate _ B C)))
    (d : Dye S A ι) :
    act e f (act σ g d) = act (σ.trans e) (fun i => (Frame.seq _ (g i) (f (σ i)))) d :=
  Dye.ext (funext fun _ => Tile.act_seq ..)

def perm (σ : ι ≃ κ) (d : Dye S A ι) : Dye S A κ :=
  act σ (fun _ => S.F.id A) d

lemma perm_refl (d : Dye S A ι) : perm (.refl _) d = d :=
  Dye.ext (funext fun _ => Tile.perm_refl _)

variable (z : (Frame.Gate _ (Frame.box _ A B) C))

def tensor (d : Dye S A ι) (e : Dye S B κ) : Dye S C (ι × κ) where
  hue v := Tile.tensor z (d.hue v) (e.hue v)
  rare := (d.rare.and e.rare).mono fun v h => by simp [h.1,h.2]

lemma hue_tensor (d : Dye S A ι) (e : Dye S B κ) (v) :
    (tensor z d e).hue v = Tile.tensor z (d.hue v) (e.hue v) := rfl

@[simp] lemma tensor_zero : tensor z (0 : Dye S A ι) (0 : Dye S B κ) = 0 :=
  Dye.ext (funext fun _ => Tile.tensor_zero _)

lemma tensor_act (σ : ι ≃ τ) (g : ι → ((Frame.Gate _ A A))) (d : Dye S A ι)
    (f : κ ≃ υ) (h : κ → ((Frame.Gate _ B B))) (e : Dye S B κ) :
    tensor z (act σ g d) (act f h e) =
      act (σ.prodCongr f) (fun p => Wire.parallel z (g p.1) (h p.2)) (tensor z d e) :=
  Dye.ext (funext fun _ => Tile.tensor_act ..)

lemma tensor_swap (z' : (Frame.Gate _ (Frame.box _ B A) C)) (d : Dye S A ι) (e : Dye S B κ) :
    act (Equiv.prodComm ..) (fun _ => (Frame.seq _ (Frame.inv _ z) (Frame.seq _ (S.F.swap _ _) z'))) (tensor z d e) =
      tensor z' e d := Dye.ext (funext fun _ => Tile.tensor_swap ..)

lemma tensor_assoc {D E T : S.F} (p : (Frame.Gate _ (Frame.box _ A B) D)) (q : (Frame.Gate _ (Frame.box _ D C) T))
    (r : (Frame.Gate _ (Frame.box _ B C) E)) (s : (Frame.Gate _ (Frame.box _ A E) T))
    (h : (Frame.seq _ (Frame.par _ p (S.F.id C)) q) = (Frame.seq _ (S.F.assoc A B C) (Frame.seq _ (Frame.par _ (S.F.id A) r) s)))
    (x : Dye S A ι) (y : Dye S B κ) (t : Dye S C τ) :
    perm (Equiv.prodAssoc ..) (tensor q (tensor p x y) t) =
      tensor s x (tensor r y t) :=
  Dye.ext (funext fun _ => Tile.tensor_assoc _ _ _ _ h ..)

def Part (e : ι → κ) (d : Dye S A ι) (a : Dye S A κ) :=
  ∀ v, Tile.Part e (d.hue v) (a.hue v)

variable [∀ v, Polished (S.Y v)] {e : ι → κ} {x : Dye S A ι} {y : Dye S A κ}

lemma Part.trans (p : Part e x y) {f : κ → τ} {t}
    (q : Part f y t) : Part (fun i => f (e i)) x t :=
  fun v => (p v).trans (q v)

lemma part_refl (x : Dye S A ι) : Part id x x :=
  fun _ => Tile.part_refl _

lemma part_zero (i : ι → κ) (hi : Function.Injective i) :
    Part i (0 : Dye S A ι) 0 := fun _ => Tile.part_zero i hi

lemma part_single {i : ι → κ} {v : P} {a : Tile (S.Y v) A ι} {b : Tile (S.Y v) A κ}
    (h : Tile.Part i a b) : Part i (single v a) (single v b) := by
  intro w
  by_cases e : w = v
  · subst w; simpa
  rw [hue_single_ne e, hue_single_ne e]
  exact Tile.part_zero _ h.inj

lemma part_perm (σ : ι ≃ κ) (x : Dye S A ι) : Part σ x (perm σ x) :=
  fun _ => Tile.part_perm _ _

lemma Part.act (p : Part e x y)
    (σ : ι ≃ τ) (f : κ ≃ υ) (g : ι → ((Frame.Gate _ A A))) (h : κ → ((Frame.Gate _ A A)))
    (d : τ → υ)
    (ht : ∀ i, f (e i) = d (σ i)) (hg : ∀ i, h (e i) = g i) :
    Part d (act σ g x) (act f h y) :=
  fun v => (p v).act σ f g h d ht hg

lemma Part.tensor (p : Part e x y) {f : τ → υ}
    {x' : Dye S B τ} {y'} (q : Part f x' y') :
    Part (Prod.map e f) (tensor z x x') (tensor z y y') :=
  fun v => (p v).tensor z (q v)

lemma part_unit_right (u : (Frame.Gate _ S.F.unit B)) (p : (Frame.Gate _ (Frame.box _ A B) A))
    (h : (Frame.seq _ (Frame.par _ (S.F.id A) u) p) = S.F.unitor A) (x : Dye S A ι) (j : κ) :
    Part (fun i => (i,j)) x (tensor p x 0) :=
  fun _ => Tile.part_unit_right u p h _ j

lemma part_unit_left (u : (Frame.Gate _ S.F.unit B)) (p : (Frame.Gate _ (Frame.box _ B A) A))
    (h : (Frame.seq _ (Frame.par _ u (S.F.id A)) p) = (Frame.seq _ (S.F.swap _ _) (S.F.unitor A))) (x : Dye S A ι) (j : κ) :
    Part (fun i => (j,i)) x (tensor p 0 x) :=
  fun _ => Tile.part_unit_left u p h _ j

lemma test {y t : Dye S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : Dye S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x' t ∧ x ≤ x') :
    y ≤ t := by
  intro v
  apply Tile.test
  intro j
  obtain ⟨_,_,_,_,_,a,b,c,r⟩ := h j
  exact ⟨_,_,_,_,_,a,b v,c v,r v⟩

lemma test_eq {y t : Dye S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x : Dye S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x t) :
    y = t := by
  apply Dye.ext
  funext v
  apply Tile.test_eq
  intro j
  obtain ⟨_,_,_,_,a,b,c⟩ := h j
  exact ⟨_,_,_,_,a,b v,c v⟩

variable {D : Type*} {I : D → Type} [∀ p, Fintype (I p)] {d : ∀ p, I p → κ}

def pack (hd : Divides d) (x : ∀ p, Dye S A (I p)) : Dye S A κ where
  hue v := Tile.pack hd (fun p => (x p).hue v)
  rare := by
    filter_upwards [eventually_all.mpr fun p : hd.live => (x p).rare] with v hv
    apply Tile.zero_of_parts
    intro j
    obtain ⟨p,i,rfl⟩ := hd.cover j
    refine ⟨I p,inferInstance,d p,⟨i,rfl⟩,?_⟩
    rw [← hv ⟨p,(hd.mem_live p).mpr ⟨i⟩⟩]
    exact Tile.part_pack hd (fun p => (x p).hue v) p

lemma part_pack (hd : Divides d) (x : ∀ p, Dye S A (I p)) (p) :
    Part (d p) (x p) (pack hd x) :=
  fun v => Tile.part_pack hd (fun p => (x p).hue v) p

end Dye
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingDye

/- C03.Casting.Amp -/
noncomputable section FromC03CastingAmp

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Row

open Conjectures.Bsd.SeedC03.HeckeWeil AR G
open scoped BigOperators

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W]
  {I J K : Slots}

lemma capped_lay (e : K × I ≃ J) (x : K → Row W A I)
    (h : ∀ k, Capped (x k)) : Capped (lay e x) := by
  obtain ⟨d,hd⟩ := Band.common x h
  exact ⟨_, _, (inCap_lay ..).mpr hd⟩

lemma Piece.capped {e : I → J} {x : Row W A I} {y} (p : Piece e x y)
    (hy : Capped y) : Capped x := by
  obtain ⟨a,b,h⟩ := hy
  exact ⟨_,_,p.cap h⟩

lemma len_lay (e : K × I ≃ J) (x : K → Row W A I) :
    len (lay e x) = 𝔼 k, len (x k) := by rw [lay, len_act, len_stack]

variable {P : Type*}

structure Amp (T : P → Slots) where
  N : Slots
  K : P → Slots
  grid (p) : K p × T p ≃ N

namespace Amp

variable {T : P → Slots}

lemma exists_amp [Fintype P] (T : P → Slots) : Nonempty (Amp T) := by
  let n := ∏ p, Fintype.card (T p)
  have hn : 0 < n := Finset.prod_pos fun _ _ => Fintype.card_pos
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let N := Slots.of (Fin n)
  have k (p) : ∃ K : Slots, Nonempty (K × T p ≃ N) := by
    obtain ⟨m,hm⟩ : Fintype.card (T p) ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp
      (Nat.pos_of_ne_zero fun h => hn.ne' (by rw [hm,h,Nat.mul_zero]))
    refine ⟨Slots.of (Fin m), ⟨Fintype.equivOfCardEq ?_⟩⟩
    change Fintype.card (Fin m × T p) = Fintype.card (Fin n)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, ← hm]
  choose K h using k
  exact ⟨⟨N,K,fun p => (h p).some⟩⟩

variable (a : Amp T) {e : ∀ p, T p → J} (he : Divides e)

def color (he : Divides e) (j : J) := (he.equiv.symm j).1

lemma color_apply (p i) : color he (e p i) = p :=
  congrArg Sigma.fst (he.equiv.symm_apply_apply ⟨p,i⟩)

def twist (he : Divides e) (z : J × a.N) : J × a.N :=
  let p := he.equiv.symm z.1
  let q := (a.grid p.1).symm z.2
  (e p.1 q.2, a.grid p.1 (q.1,p.2))

lemma twist_apply (p i j k) :
    a.twist he (e p i, a.grid p (k,j)) = (e p j, a.grid p (k,i)) := by
  have h : he.equiv.symm (e p i) = ⟨p,i⟩ := he.equiv.symm_apply_apply ⟨p,i⟩
  unfold twist
  dsimp only
  rw [h]
  simp

def perm (he : Divides e) : J × a.N ≃ (a.N.prod J) :=
  have h : Function.Involutive (a.twist he) := by
    rintro ⟨j,n⟩
    obtain ⟨p,i,rfl⟩ := he.cover j
    obtain ⟨⟨k,b⟩,rfl⟩ := (a.grid p).surjective n
    rw [twist_apply, twist_apply]
  h.toPerm.trans (Equiv.prodComm ..)

lemma perm_apply (p i j k) :
    a.perm he (e p i, a.grid p (k,j)) = (a.grid p (k,i), e p j) :=
  congrArg Prod.swap (a.twist_apply he p i j k)

def repeatRow (p) (x : Row W A (T p)) := lay (a.grid p) (fun _ => x)

lemma compare [Polished W] (y : Row W A J) (hy : Capped y)
    (x : ∀ p, Row W A (T p)) (hx : ∀ p, Piece (e p) (x p) y) :
    lay (J := a.N.prod J) (.refl _) (fun _ : a.N => y) =
      lay (a.perm he) (fun j => a.repeatRow (color he j) (x (color he j))) := by
  have cx (p) := (hx p).capped hy
  have cr (p) : Capped (a.repeatRow p (x p)) := capped_lay _ _ fun _ => cx p
  have c := capped_lay (J := a.N.prod J) (.refl _) (fun _ : a.N => y) (fun _ => hy)
  have c' := capped_lay (a.perm he)
    (fun j => a.repeatRow (color he j) (x (color he j))) (fun _ => cr _)
  apply test_eq c c'
  rintro ⟨n,j⟩
  obtain ⟨p,i,rfl⟩ := he.cover j
  refine ⟨T p, fun i => (n, e p i), x p, ⟨i,rfl⟩,
    (hx p).trans (piece_lay (J := a.N.prod J) (.refl _) _ (fun _ => hy) n) c, ?_⟩
  obtain ⟨⟨k,b⟩,rfl⟩ := (a.grid p).surjective n
  have pc := piece_lay (a.perm he)
    (fun j => a.repeatRow (color he j) (x (color he j))) (fun _ => cr _) (e p b)
  rw [color_apply] at pc
  have px := (piece_lay (a.grid p) (fun _ => x p) (fun _ => cx p) k).trans pc c'
  rwa [← funext (fun i => a.perm_apply he p b i k)]

lemma color_expect [Fintype P] (f : P → ℝ) :
    Fintype.card J * (𝔼 j, f (color he j)) =
      ∑ p, Fintype.card (T p) * f p := by
  rw [← Finset.card_univ, Finset.card_mul_expect, ← he.equiv.sum_comp,
    Fintype.sum_sigma]
  change ∑ p, ∑ i, f (color he (e p i)) = _
  simp only [color_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma color_all (q : P → Prop) :
    (∀ j, q (color he j)) ↔ ∀ p, q p :=
  ⟨fun h p => color_apply he p (Classical.ofNonempty) ▸ h _, fun h _ => h _⟩

end Amp

variable {T : P → Slots} {e : ∀ p, T p → J}

theorem len_pack [Fintype P] [Polished W] (he : Divides e)
    (y : Row W A J) (hy : Capped y)
    (x : ∀ p, Row W A (T p)) (hx : ∀ p, Piece (e p) (x p) y) :
    Fintype.card J * len y = ∑ p, Fintype.card (T p) * len (x p) := by
  obtain ⟨a⟩ := Amp.exists_amp T
  have h := congrArg len (a.compare he y hy x hx)
  simp only [Amp.repeatRow, len_lay, Fintype.expect_const] at h
  rw [h]
  exact Amp.color_expect he (fun p => len (x p))

section degree

variable {D : Type} {ν : D → ℝ} (S : Stage ν) {A : S.F}

lemma finite_lay (f : K × I ≃ J) (x : K → Row S.X A I) :
    S.h (lay f x) ≠ ⊤ ↔ ∀ k, S.h (x k) ≠ ⊤ := by
  rw [lay, S.h_act, S.h_stack]
  constructor
  · intro h k
    suffices ∑ i, S.h (x i) ≠ ⊤ from WithTop.sum_ne_top.mp this k (Finset.mem_univ k)
    intro w
    apply h
    rw [w, WithTop.mul_top]
    simp
  · exact fun h => WithTop.mul_ne_top WithTop.coe_ne_top
      (WithTop.sum_ne_top.mpr (fun i _ => h i))

theorem finite_pack [Finite P] [Polished S.X] (he : Divides e)
    (y : Row S.X A J) (hy : Capped y)
    (x : ∀ p, Row S.X A (T p)) (hx : ∀ p, Piece (e p) (x p) y) :
    S.h y ≠ ⊤ ↔ ∀ p, S.h (x p) ≠ ⊤ := by
  let := Fintype.ofFinite P
  obtain ⟨a⟩ := Amp.exists_amp T
  have h := congrArg (fun r => S.h r ≠ ⊤) (a.compare he y hy x hx)
  simp only [Amp.repeatRow, finite_lay, forall_const] at h
  rw [h]
  exact Amp.color_all he (fun p => S.h (x p) ≠ ⊤)

abbrev Ref (A : S.F) (I : Slots) := S.Ref ((Frame.box _ (S.F.copy I) A))

def layRef (f : K × I ≃ J) (z : K → Ref S A I) : Ref S A J :=
  fun v => lay f (fun k => z k v)

lemma valid_lay (f : K × I ≃ J) (z : K → Ref S A I) (hz : ∀ k, S.Valid (z k)) :
    S.Valid (layRef S f z) :=
  (Stage.valid_stack K hz).act (layGate A f)

lemma val_lay (f : K × I ≃ J) (z : K → Ref S A I) (x : K → Row S.X A I)
    (hz : ∀ k, S.Valid (z k)) (hx : ∀ k, S.h (x k) ≠ ⊤) :
    S.val (layRef S f z) (lay f x) = 𝔼 k, S.val (z k) (x k) :=
  (S.val_act (layGate A f) (fun v => stack K (fun k => z k v)) (stack K x)).trans
    (S.val_stack K hz hx)

open Amp in
theorem val_pack [Fintype P] [Polished S.X] [∀ v, Polished (S.Y v)] (he : Divides e)
    (y : Row S.X A J) (hy : Capped y) (fy : S.h y ≠ ⊤)
    (z : Ref S A J) (hz : S.Valid z)
    (x : ∀ p, Row S.X A (T p)) (hx : ∀ p, Piece (e p) (x p) y)
    (w : ∀ p, Ref S A (T p)) (vw : ∀ p, S.Valid (w p))
    (hw : ∀ p v, Piece (e p) (w p v) (z v)) :
    Fintype.card J * S.val z y = ∑ p, Fintype.card (T p) * S.val (w p) (x p) := by
  obtain ⟨a⟩ := Amp.exists_amp T
  have fx := (finite_pack S he y hy x hx).mp fy
  let w' (p) := layRef S (a.grid p) (fun _ => w p)
  have vw' (p) : S.Valid (w' p) := valid_lay S _ _ (fun _ => vw p)
  have e' (p) : S.val (w' p) (a.repeatRow p (x p)) = S.val (w p) (x p) :=
    (val_lay S (a.grid p) (fun _ => w p) (fun _ => x p) (fun _ => vw p)
      (fun _ => fx p)).trans (Fintype.expect_const _)
  have rz : layRef S (J := a.N.prod J) (.refl _) (fun _ : a.N => z) =
      layRef S (a.perm he) (fun j => w' (color he j)) := by
    funext v
    exact a.compare he (z v) (hz.cap v) (fun p => w p v) (fun p => hw p v)
  have h := congrArg₂ S.val rz (a.compare he y hy x hx)
  have fx' (p) : S.h (a.repeatRow p (x p)) ≠ ⊤ :=
    (finite_lay S _ _).mpr (fun _ => fx p)
  rw [val_lay S _ _ _ (fun _ => hz) (fun _ => fy), Fintype.expect_const,
    val_lay S _ _ _ (fun _ => vw' _) (fun _ => fx' _)] at h
  simp only [e'] at h
  rw [h]
  exact color_expect he (fun p => S.val (w p) (x p))

end degree
end Conjectures.Bsd.BookModel.C02.Row

end
end
end FromC03CastingAmp

/- C03.Casting.Mass -/
noncomputable section FromC03CastingMass

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting.Chip
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

open scoped Classical in
def mass (x : Chip S A ι) : ℝ :=
  if h : Nonempty ι then Fintype.card ι * len (x.tile.row h) else 0

def Reg (x : Chip S A ι) : Prop := ∀ h, S.h (x.tile.row h) ≠ ⊤

open scoped Classical in

def deg (d : Dye S A ι) (x : Chip S A ι) : ℝ :=
  if h : Nonempty ι then Fintype.card ι * S.val (d.ref h) (x.tile.row h) else 0

lemma mass_eq (x : Chip S A ι) (h : Nonempty ι) :
    x.mass = Fintype.card ι * len (x.tile.row h) := dite_eq_left h

lemma reg_iff (x : Chip S A ι) (h : Nonempty ι) :
    x.Reg ↔ S.h (x.tile.row h) ≠ ⊤ := ⟨fun r => r h, fun r _ => r⟩

lemma deg_eq (d : Dye S A ι) (x : Chip S A ι) (h : Nonempty ι) :
    deg d x = Fintype.card ι * S.val (d.ref h) (x.tile.row h) := dite_eq_left h

section
variable [IsEmpty ι]

lemma mass_empty (x : Chip S A ι) : x.mass = 0 := dite_eq_right (not_nonempty_iff.mpr ‹_›)
lemma reg_empty (x : Chip S A ι) : x.Reg := fun h => isEmptyElim h.some
lemma deg_empty (d : Dye S A ι) (x : Chip S A ι) : deg d x = 0 :=
  dite_eq_right (not_nonempty_iff.mpr ‹_›)

end

@[simp] lemma mass_bot : (⊥ : Chip S A ι).mass = 0 := by simp [mass]

@[simp] lemma mass_top : (⊤ : Chip S A ι).mass = Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [mass_empty]
  | inr h => rw [mass_eq _ h]; simp; exact Lat.rate_one _

lemma mass_val (x y : Chip S A ι) :
    (x ⊓ y).mass + (x ⊔ y).mass = x.mass + y.mass := by
  unfold mass
  split
  · simp [← mul_add, len_val]
  · rfl

lemma mass_mono : Monotone (mass : Chip S A ι → ℝ) := by
  intro x y h
  unfold mass
  split
  · exact mul_le_mul_of_nonneg_left (len_mono (h _)) (Nat.cast_nonneg _)
  · exact le_rfl

lemma Clean.reg {x : Chip S A ι} (h : x.Clean) : x.Reg := by
  intro k
  rw [h k]
  exact WithTop.coe_ne_top

@[simp] lemma reg_top : (⊤ : Chip S A ι).Reg := clean_top.reg
@[simp] lemma reg_bot : (⊥ : Chip S A ι).Reg := clean_bot.reg

lemma Clean.deg {x : Chip S A ι} (h : x.Clean) : deg 0 x = 0 := by
  unfold Chip.deg
  split
  · simp [Stage.val, h _]
  · rfl

lemma deg_nonpos (x : Chip S A ι) : deg 0 x ≤ 0 := by
  unfold deg
  split
  · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (S.val_zero_nonpos _)
  · exact le_rfl

@[simp] lemma deg_bot (d : Dye S A ι) : deg d ⊥ = 0 := by simp [deg]

@[simp] lemma deg_zero_top : deg (0 : Dye S A ι) ⊤ = 0 := clean_top.deg

lemma deg_mono {d e : Dye S A ι} (h : d ≤ e) (x : Chip S A ι) :
    deg d x ≤ deg e x := by
  unfold deg
  split
  · exact mul_le_mul_of_nonneg_left (S.val_mono (d.valid _) (e.valid _)
      (fun v => h v _) (x.ind _).1) (Nat.cast_nonneg _)
  · exact le_rfl

lemma deg_inc_le {d e : Dye S A ι} {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v, e.hue v ≤ (d.hue v).slide (t v)) {x y : Chip S A ι} (k : x ≤ y) :
    deg e y - deg d y - (deg e x - deg d x) ≤ (∑ᶠ v, ν v * t v) * (y.mass - x.mass) := by
  unfold deg mass
  split
  · rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, mul_left_comm (∑ᶠ v, _)]
    exact mul_le_mul_of_nonneg_left (S.val_inc_le (d.valid _) (e.valid _) ht
      (fun v => h v _) (k _)) (Nat.cast_nonneg _)
  · simp

lemma deg_indep (d a b o : Dye S A ι)
    (h : ∀ v, d.hue v = a.hue v ∧ o.hue v = b.hue v ∨
      d.hue v = b.hue v ∧ o.hue v = a.hue v)
    (x : Chip S A ι) :
    deg d x + deg o x = deg a x + deg b x := by
  classical
  rcases isEmpty_or_nonempty ι with e|k
  · simp [deg_empty]
  simp only [fun z => deg_eq z x k, ← mul_add]
  congr 1
  obtain ⟨s,hd,ha,hb,ho⟩ := ((d.valid k).prize.and ((a.valid k).prize.and
    ((b.valid k).prize.and (o.valid k).prize))).exists
  simp only [Stage.val, hd, ha, hb, ho, sub_add_sub_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp only [Dye.ref]
  rcases h v with e|e
  · rw [e.1,e.2]
  · rw [e.1,e.2,add_comm]

section action
variable [Polished S.X] [Cell.ExactTheory]
  (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A A)))

lemma reg_line (x : Chip S A ι) :
    (map (Wire.line σ g) x).Reg ↔ x.Reg := by
  unfold Reg
  simp only [tile_line,Tile.row_act,S.h_act]
  exact ⟨fun r h => r (h.map σ), fun r _ => r _⟩

lemma deg_line (d : Dye S A ι) (x : Chip S A ι) :
    deg (Dye.act σ g d) (map (Wire.line σ g) x) = deg d x := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : IsEmpty κ := ⟨fun j => h.false (σ.symm j)⟩
    simp [deg_empty]
  | inr h =>
    rw [deg_eq _ _ (h.map σ), deg_eq _ _ h, Fintype.card_congr σ, tile_line,
      Tile.row_act]
    exact congrArg _ (S.val_act _ (d.ref h) _)

end action

variable {D : Type*} {I : D → Type} {e : ∀ p, I p → κ}

private lemma sum_live (he : Divides e) (f : D → ℝ) (hf : ∀ p, IsEmpty (I p) → f p = 0) :
    ∑ᶠ p, f p = ∑ p : he.live, f p := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach]
  exact finsum_eq_sum_of_support_subset _ (fun p hp =>
    (he.mem_live p).mpr (by_contra fun h => hp (hf p (not_nonempty_iff.mp h))))

private lemma ne_live (he : Divides e) (p : he.live) : Nonempty (I p) :=
  (he.mem_live p).mp p.2

private lemma empty_live (he : Divides e) [IsEmpty κ] : IsEmpty ↥he.live :=
  ⟨fun p => isEmptyElim (e p (ne_live he p).some)⟩

private lemma div_live (he : Divides e) :
    Divides (fun p : he.live => e p) :=
  he.restrict _ (fun p => (he.mem_live p).mpr)

variable [Polished S.X] [∀ p, Fintype (I p)]

lemma mass_pack (he : Divides e) (x : ∀ p, Chip S A (I p)) (y)
    (h : ∀ p, Part (e p) (x p) y) :
    y.mass = ∑ᶠ p, (x p).mass := by
  rw [sum_live he _ (fun _ _ => mass_empty _)]
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    have := empty_live he
    simp [mass_empty]
  | inr k =>
    rw [mass_eq y k]
    simp only [fun p : he.live => mass_eq (x p) (ne_live he p)]
    exact Row.len_pack (T := fun p => tray _ (ne_live he p)) (div_live he) (y.tile.row k)
      (y.tile.cap k) (fun p => (x p).tile.row (ne_live he p)) (fun p => h p _)

lemma reg_pack (he : Divides e) (x : ∀ p, Chip S A (I p)) (y)
    (h : ∀ p, Part (e p) (x p) y) :
    y.Reg ↔ ∀ p, (x p).Reg := by
  rcases isEmpty_or_nonempty κ with k|k
  · exact iff_of_true (reg_empty _) (fun p hp => isEmptyElim (e p hp.some))
  rw [reg_iff y k, Row.finite_pack S (T := fun p => tray _ (ne_live he p)) (div_live he)
    (y.tile.row k) (y.tile.cap k) (fun p => (x p).tile.row (ne_live he p)) (fun p => h p _)]
  exact ⟨fun t p hp => t ⟨p,(he.mem_live p).mpr hp⟩, fun t p => t p _⟩

lemma deg_pack [∀ v, Polished (S.Y v)] (he : Divides e)
    (x : ∀ p, Chip S A (I p)) (y) (h : ∀ p, Part (e p) (x p) y)
    (d : ∀ p, Dye S A (I p)) (z) (r : ∀ p, Dye.Part (e p) (d p) z)
    (hy : y.Reg) :
    deg z y = ∑ᶠ p, deg (d p) (x p) := by
  rw [sum_live he _ (fun _ _ => deg_empty _ _)]
  cases isEmpty_or_nonempty κ with
  | inl _ =>
    have := empty_live he
    simp [deg_empty]
  | inr k =>
    rw [deg_eq z y k]
    simp only [fun p : he.live => deg_eq (d p) (x p) (ne_live he p)]
    exact Row.val_pack S (T := fun p => tray _ (ne_live he p)) (div_live he) (y.tile.row k)
      (y.tile.cap k) (hy k) (z.ref k) (z.valid k)
      (fun p => (x p).tile.row (ne_live he p)) (fun p => h p _)
      (fun p => (d p).ref (ne_live he p)) (fun p => (d p).valid _) (fun p v => r p v _)

end Conjectures.Bsd.BookModel.C03.Casting.Chip

end
end
end FromC03CastingMass
