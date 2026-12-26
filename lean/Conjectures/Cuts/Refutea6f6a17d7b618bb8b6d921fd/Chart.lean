import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Carpet

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.Casting.Chart -/
noncomputable section FromC03CastingChart

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots}

abbrev Uno : Slots := Slots.of Unit

structure Chart (X : Shape c) (a : c.g.G) (I : Slots) where
  lab : I ≃ X.Slot a
  only {b : c.g.G} : X.Slot b → b = a

namespace Chart

def spot (a : c.g.G) : Chart (Shape.dot a) a Uno where
  lab :=
    { toFun := fun _ => Shape.spot _
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Shape.spot_eq _ }
  only := Shape.slot_dot

def column (a : c.g.G) (I : Slots) : Shape c where
  keys := Set.range (fun i : I => ([(Fintype.equivFin I i).val],a))
  fin := Set.finite_range _
  parse := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ l m h
    exact Prod.ext (congrArg (fun n => [n]) (List.cons.inj h).1) rfl

def spread (a : c.g.G) (I : Slots) : Chart (column a I) a I where
  lab := Equiv.ofBijective (fun i => ⟨_,⟨i,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact (Fintype.equivFin I).injective
        (Fin.ext (List.cons.inj (congrArg Shape.Slot.val h)).1)
    · intro j
      obtain ⟨i,h⟩ := j.mem
      exact ⟨i,Shape.Slot.ext (congrArg Prod.fst h)⟩)
  only j := by
    obtain ⟨i,h⟩ := j.mem
    exact congrArg Prod.snd h.symm

lemma off (C : Chart X a I) (h : b ≠ a) : IsEmpty (X.Slot b) :=
  ⟨fun i => h (C.only i)⟩

def prod (C : Chart X a I) (D : Chart Y b J) (h : a*b=d) :
    Chart (X*Y) d (I.prod J) where
  lab := (C.lab.prodCongr D.lab).trans <|
    Equiv.ofBijective (X.cat Y h) ⟨X.cat_inj Y h,by
      intro k
      obtain ⟨a',b',_,i,j,rfl⟩ := X.cat_cover Y k
      obtain rfl := C.only i
      obtain rfl := D.only j
      exact ⟨(i,j),rfl⟩⟩
  only k := by
    obtain ⟨a',b',p,i,j,_⟩ := X.cat_cover Y k
    rw [← p,C.only i,D.only j,h]

lemma lab_prod (C : Chart X a I) (D : Chart Y b J) (h : a*b=d) (i j) :
    (C.prod D h).lab (i,j) = X.cat Y h (C.lab i,D.lab j) := rfl

def atGrade {M : c.g.G → Type*} (z : ∀ b, M b) (a) (x : M a) (b) : M b :=
  open Classical in if h : a = b then h ▸ x else z b

@[simp] lemma atGrade_self {M : c.g.G → Type*} (z : ∀ b, M b) (a) (x : M a) :
    atGrade z a x a = x := by simp [atGrade]

open Wire
variable (C : Chart X a I) (D : Chart Y a J)

def Shows (m : Wire (c.g.R a) I J) (f : Ribbon X Y) :=
  Section C.lab D.lab m (f a)

def wire (m : Wire (c.g.R a) I J) : Ribbon X Y :=
  .mk (atGrade (fun _ => 0) a (Matrix.of (fun j i => m (D.lab.symm j) (C.lab.symm i))))

lemma shows_iff (m : Wire (c.g.R a) I J) (f : Ribbon X Y) :
    C.Shows D m f ↔ ∀ j i, f a (D.lab j) (C.lab i) = m j i :=
  section_equiv ..

lemma shows (m : Wire (c.g.R a) I J) : C.Shows D m (C.wire D m) := by
  rw [shows_iff]
  intro j i
  simp [wire, Ribbon.mk]

lemma shows_unit [DecidableEq I] : C.Shows C 1 (.unit X) :=
  Section.one

lemma shows_scal [DecidableEq I] (q : ℚ) :
    C.Shows C (q • 1) (.scal X q) := by
  rw [shows_iff]
  simp [Ribbon.scal_apply, Matrix.one_apply]

lemma shows_zero : C.Shows D 0 0 :=
  (shows_iff ..).mpr (fun _ _ => rfl)

lemma shows_cast (p : X = Y) (e : I ≃ J)
    (h : ∀ i, Shape.castSlot p a (C.lab i) = D.lab (e i)) :
    C.Shows D (fwd _ e) (.cast p) :=
  section_fwd _ (Shape.castSlot p a) h

lemma shows_braid (C : Chart X a I) (D : Chart Y b J) (p : a*b=d) :
    (C.prod D p).Shows (D.prod C (Grading.rev p))
      (line (Equiv.prodComm I J) (fun _ => c.g.twist p)) (.braid X Y) :=
  (section_line (e := C.lab.prodCongr D.lab) (f := D.lab.prodCongr C.lab)
    (Equiv.prodComm I J) (Equiv.prodComm ..)
    (fun _ => c.g.twist p) (fun _ => c.g.twist p)
    (fun _ => rfl) (fun _ => rfl)).trans (Ribbon.braid_sec X Y p)

namespace Shows
variable {C D} {m m' : Wire (c.g.R a) I J} {f g : Ribbon X Y}

lemma comp {E : Chart Z a K} {n t} (q : D.Shows E n t) (p : C.Shows D m f) :
    C.Shows E (n*m) (t.comp f) :=
  Section.mul q p

lemma add (p : C.Shows D m f) (q : C.Shows D m' g) :
    C.Shows D (m+m') (f+g) :=
  Section.add p q

lemma sum {α : Type*} {m : α → Wire (c.g.R a) I J} {f : α → Ribbon X Y}
    (p : ∀ i, C.Shows D (m i) (f i)) (s : Finset α) :
    C.Shows D (∑ i ∈ s, m i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using C.shows_zero D
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (p i).add ih

lemma same (p : C.Shows D m f) (q : C.Shows D m' g) (e : m = m') : f = g := by
  subst m'
  apply Ribbon.ext
  intro b
  by_cases h : b = a
  · subst b
    ext j i : 1
    obtain ⟨j,rfl⟩ := D.lab.surjective j
    obtain ⟨i,rfl⟩ := C.lab.surjective i
    rw [shows_iff] at p q
    rw [p,q]
  · have := C.off h
    exact Matrix.ext fun _ i => isEmptyElim i

lemma tensor {T : Shape c} {E : Chart Z b K} {F : Chart T b L} {n v}
    (h : a*b=d) (p : C.Shows D m f) (q : E.Shows F n v) :
    (C.prod E h).Shows (D.prod F h)
      (Wire.tensor (c.g.zip h) m n) (f.tensor v) :=
  (Section.tensor (z := c.g.zip h) p q).trans (f.sec v h)

end Shows

lemma part_fwd [Cell.ExactTheory] {A : c.S.F}
    {ι τ : Type} [Fintype ι] [Fintype τ] (e : ι ≃ τ) (x : Chip c.S A ι) :
    Chip.Part e x (Chip.map (fwd _ e) x) := by
  rw [Chip.Part, Chip.tile_fwd]
  exact Tile.part_perm _ _

abbrev Core (a : c.g.G) (I : Slots) := Chip c.S (c.g.R a) I

def Contains (x : Core a I) (u : Ledger X) :=
  Chip.Part C.lab x (u a)

lemma contains_bot : C.Contains ⊥ ⊥ :=
  Tile.part_zero _ C.lab.injective

lemma contains_top : C.Contains ⊤ ⊤ :=
  Tile.part_flat _ C.lab.injective _

def cut [Cell.ExactTheory] (x : Core a I) : Ledger X :=
  .mk (atGrade (fun _ => ⊥) a (Chip.map (fwd _ C.lab) x))

lemma contains [Cell.ExactTheory] (x : Core a I) : C.Contains x (C.cut x) := by
  rw [Contains, cut, Ledger.mk, atGrade_self]
  exact part_fwd _ _

lemma covers : Divides (fun _ : Unit => (C.lab : I → X.Slot a)) where
  inj _ := C.lab.injective
  eq _ := rfl
  cover i := ⟨(),C.lab.surjective i⟩

namespace Contains
variable {C} {x y : Core a I} {u v : Ledger X}

lemma same (p : C.Contains x u) (q : C.Contains y v) (e : x = y) : u = v := by
  subst y
  apply Ledger.ext
  intro b
  by_cases h : b = a
  · subst b
    exact Chip.test_eq fun i => ⟨_,_,_,x,C.lab.surjective i,p,q⟩
  · have := C.off h
    exact Subsingleton.elim ..

lemma inf (p : C.Contains x u) (q : C.Contains y v) :
    C.Contains (x ⊓ y) (u ⊓ v) :=
  Chip.Part.inf p q

lemma sup (p : C.Contains x u) (q : C.Contains y v) :
    C.Contains (x ⊔ y) (u ⊔ v) :=
  Chip.Part.sup p q

lemma fsup {α : Type*} {x : α → Core a I} {u : α → Ledger X}
    (p : ∀ i, C.Contains (x i) (u i)) (s : Finset α) :
    C.Contains (s.sup x) (s.sup u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using C.contains_bot
  | insert i _ _ ih => rw [Finset.sup_insert,Finset.sup_insert]; exact (p i).sup ih

lemma len_eq (p : C.Contains x u) :
    len u = c.g.weight a * Chip.mass x := by
  rw [(Ledger.tally_len u).only a]
  · rw [Chip.mass_pack C.covers (fun _ => x) _ (fun _ => p)]
    simp [finsum_eq_sum_of_fintype]
  · intro b h
    have := C.off h
    exact Chip.mass_empty _

lemma reg (p : C.Contains x u) (hx : x.Reg) : u.Reg := by
  intro b
  by_cases h : b = a
  · subst b
    exact (Chip.reg_pack C.covers (fun _ => x) _ (fun _ => p)).mpr (fun _ => hx)
  · have := C.off h
    exact Chip.reg_empty _

lemma deg_eq (p : C.Contains x u) (hx : x.Reg)
    {t : Dye c.S (c.g.R a) I} {s : Palette X} (h : Dye.Part C.lab t (s a)) :
    Ledger.deg s u = c.g.weight a * Chip.deg t x := by
  rw [(Ledger.tally_deg s u).only a]
  · rw [Chip.deg_pack C.covers (fun _ => x) _ (fun _ => p)
      (fun _ => t) _ (fun _ => h) (p.reg hx a)]
    simp [finsum_eq_sum_of_fintype]
  · intro b k
    have := C.off k
    exact Chip.deg_empty ..

variable [Cell.ExactTheory]

lemma map {D m} {f : Ribbon X Y} (p : C.Contains x u)
    (q : C.Shows (J := J) D m f) :
    D.Contains (Chip.map m x) (Ledger.map f u) :=
  Chip.Part.map p D.lab.injective q

lemma right (p : C.Contains x u) (D : Chart Y b J) (h : a*b=d) :
    (C.prod D h).Contains (Chip.right (c.g.zip h) J x) (Ledger.right u Y) :=
  (Tile.Part.tensor (c.g.zip h) p
    (Tile.part_zero _ D.lab.injective)).trans (Ledger.packed_right u Y h)

end Contains

include C in
lemma rk : Ledger.rk X = c.g.weight a * Fintype.card I := by
  simpa only [Ledger.rk, Chip.mass_top] using C.contains_top.len_eq

end Chart
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingChart

/- C03.Casting.Diagonal -/
noncomputable section FromC03CastingDiagonal

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02 Wire

section

variable {F : Frame} (A : F) {ι κ τ : Type} {I J : Slots}

lemma rat_fwd (e : ι → κ) : ∃ x, rat A x = fwd A e := by
  classical
  refine ⟨Matrix.of (fun j i => if j = e i then 1 else 0), ?_⟩
  ext j i : 1
  simp [fwd_apply]

lemma rat_back (e : ι → κ) : ∃ x, rat A x = back A e := by
  obtain ⟨x,h⟩ := rat_fwd A e
  exact ⟨x.transpose, congrArg Matrix.transpose h⟩

lemma rat_mul [Fintype κ] (y : Matrix τ κ ℚ) (x : Matrix κ ι ℚ) :
    rat A (y * x) = rat A y * rat A x := Matrix.map_mul

lemma rat_one [DecidableEq ι] : rat A (1 : Matrix ι ι ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma rat_add (x y : Matrix κ ι ℚ) : rat A (x + y) = rat A x + rat A y :=
  Matrix.map_add _ (map_add _) _ _

lemma rat_zero {x : Matrix κ ι ℚ} (hx : rat A x = 0) : x = 0 := by
  ext j i
  apply (algebraMap ℚ (Entry A)).injective
  simp only [Matrix.zero_apply,map_zero]
  rw [← rat_apply,hx,Matrix.zero_apply]

def mixer (I : Slots) [DecidableEq I] (g : I.GLQ) : Wire A I I :=
  rat A (LinearMap.toMatrix' g.toLinearMap)

lemma mixer_apply (I : Slots) [DecidableEq I] (g : I.GLQ) (i j) :
    mixer A I g i j = algebraMap ℚ _ (g (Pi.single j 1) i) := by
  rw [mixer,rat_apply,LinearMap.toMatrix'_apply]
  rfl

lemma mixer_shear [DecidableEq I] (x : Matrix I I ℚ) (hx : x*x = 0) :
    ∃ g, mixer A I g = 1 + rat A x := by
  let g : I.GLQ := LinearEquiv.ofLinearMap (Matrix.toLin' (1+x)) (Matrix.toLin' (1-x))
    (by rw [← Matrix.toLin'_mul, mul_sub,mul_one,add_mul,hx,add_zero,one_mul, add_sub_cancel_right,Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, sub_mul,one_mul,mul_add,hx,add_zero,mul_one, add_sub_cancel_right,Matrix.toLin'_one])
  refine ⟨g,?_⟩
  change rat A (LinearMap.toMatrix' (Matrix.toLin' (1+x))) = _
  rw [LinearMap.toMatrix'_toLin',rat_add,rat_one]

lemma cross_zero {l r : ι → τ} [Fintype ι] [Fintype τ] (h : Fork l r) :
    (fwd A r * back A l) * (fwd A r * back A l) = 0 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (back A l),h.lr,Matrix.zero_mul,Matrix.mul_zero]

lemma mixer_cross [DecidableEq J] {l r : I → J} (h : Fork l r) :
    ∃ g, mixer A J g = 1 + fwd A r * back A l := by
  obtain ⟨x,hx⟩ := rat_fwd A r
  obtain ⟨y,hy⟩ := rat_back A l
  rw [← hx,← hy,← rat_mul]
  apply mixer_shear
  apply rat_zero A
  rw [rat_mul,rat_mul,hx,hy]
  exact cross_zero A h

variable {A} [Copies F] {W : Web F} [Lat W] [Blocks W] {d : Band}

lemma read_mixer (m : Glass W A d) (I : Slots) [DecidableEq I] (g : I.GLQ)
    (x : SlotPane W A d I) :
    m.read (Pane.mix I g x) = (m.read x).map (m.play (mixer A I g)) := by
  have e : (LinearMap.toMatrix' g.toLinearMap).mulVecLin = g.toLinearMap :=
    Matrix.toLin'_toMatrix' _
  rw [mixer,m.play_rat,e]
  exact m.read_mix I g x

lemma mix_cross_fixed [Polished W] [DecidableEq J] {l r : I → J}
    (h : Fork l r) (g : J.GLQ) (hg : mixer A J g = 1 + fwd A r * back A l)
    {x : Row W A I} {y} (p : Row.Piece l x y) (q : Row.Piece r x y) (cy : Capped y) :
    mix J g y = y := by
  obtain ⟨d,c⟩ := Band.exists_holds cy
  let m := mirror W A d
  let X : SlotPane W A d I := ⟨x,p.cap c⟩
  let Y : SlotPane W A d J := ⟨y,c⟩
  have a := (Row.piece_iff m l X Y).mp p
  have b := (Row.piece_iff m r X Y).mp q
  let f := fwd A r * back A l
  have t (v) (hv : v ∈ m.read Y) : m.play f v ∈ m.read Y := by
    unfold f
    rw [m.play_mul,LinearMap.comp_apply]
    exact b.extend (a.down ⟨v,hv,rfl⟩)
  suffices Pane.mix J g Y = Y from congrArg Pane.val this
  apply m.injective
  rw [read_mixer,hg,map_add,m.play_one]
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact (m.read Y).add_mem hv (t v hv)
  · intro v hv
    refine ⟨_, (m.read Y).sub_mem hv (t v hv), ?_⟩
    unfold f
    rw [LinearMap.add_apply, LinearMap.id_apply, map_sub, ← LinearMap.comp_apply, ← m.play_mul,
      cross_zero A h]
    simp

end

namespace Chip

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F}
variable [Polished S.X] [Cell.ExactTheory]

lemma row_map_mixer (I : Slots) [DecidableEq I] (g : I.GLQ)
    (x : Chip S A I) (h : Nonempty I) :
    (map (mixer A I g) x).tile.row h = mix I g (x.tile.row h) := by
  suffices (map (mixer A I g) x).pane h = Pane.mix I g (x.pane h)
    from congrArg Pane.val this
  apply (model S A).injective
  rw [← read_eq, read_map, read_eq x h]
  exact (read_mixer (model S A) I g (x.pane h)).symm

variable [∀ v, Polished (S.Y v)]

lemma deg_cross_slots (I J : Slots) [DecidableEq J] {l r : I → J} (h : Fork l r)
    (d : Dye S A I) (y : Chip S A J) :
    deg (Dye.pair h d d) (map (1 + fwd A r * back A l) y) =
      deg (Dye.pair h d d) y := by
  obtain ⟨g,hg⟩ := mixer_cross A (I := I) (J := J) h
  let z := Dye.pair h d d
  have i : Nonempty I := inferInstance
  have j : Nonempty J := inferInstance
  have e : (fun v => mix J g (z.ref j v)) = z.ref j := by
    funext v
    exact mix_cross_fixed (I := I) (J := J) h g hg
      (Dye.pair_left h d d v i) (Dye.pair_right h d d v i) ((z.valid j).cap v)
  have a := S.val_mix J g (z.ref j) (y.tile.row j)
  rw [e] at a
  rw [← hg, deg_eq _ _ j, deg_eq _ _ j, row_map_mixer]
  exact congrArg _ a

variable {ι τ : Type} [Fintype ι] [Fintype τ] {l r : ι → τ}

lemma deg_cross [DecidableEq τ] (h : Fork l r) (d : Dye S A ι) (y : Chip S A τ) :
    deg (Dye.pair h d d) (map (1 + fwd A r * back A l) y) =
      deg (Dye.pair h d d) y := by
  cases isEmpty_or_nonempty ι with
  | inl i =>
    have : IsEmpty τ := ⟨fun j => (h.cover j).elim (fun e => i.false e.choose) (fun e => i.false e.choose)⟩
    rw [deg_empty,deg_empty]
  | inr i => exact deg_cross_slots (tray _ i) (tray _ (i.map l)) h d y

theorem deg_diagonal (h : Fork l r) (d : Dye S A ι) {x : Chip S A ι} (hx : x.Reg) :
    deg (Dye.pair h d d) (map (fwd A l + fwd A r) x) = deg d x := by
  classical
  have e : (1 + fwd A r * back A l) * fwd A l = fwd A l + fwd A r := by
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,h.ll,Matrix.mul_one]
  rw [← e,map_mul,deg_cross,← pair_bot h,deg_pair h d d hx reg_bot,deg_bot,add_zero]

end Chip
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingDiagonal

/- C03.Casting.Decor -/
noncomputable section FromC03CastingDecor

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
open Wire

def Decor (a : Dye S A ι) (b : Dye S A κ) (m : Wire A ι κ) : Prop :=
  ∃ σ : ι ≃ κ, ∃ g : ι → ((Frame.Gate _ A A)), line σ g = m ∧ Dye.act σ g a = b

namespace Decor

lemma one [DecidableEq ι] (a : Dye S A ι) : Decor a a 1 :=
  ⟨.refl _,_,fwd_id,Dye.perm_refl a⟩

variable {a : Dye S A ι} {b : Dye S A κ} {m : Wire A ι κ}

lemma tensor (z : (Frame.Gate _ (Frame.box _ A B) C)) (h : Decor a b m)
    {c : Dye S B τ} {d : Dye S B υ} {n} (k : Decor c d n) :
    Decor (Dye.tensor z a c) (Dye.tensor z b d) (tensor z m n) := by
  obtain ⟨σ,g,rfl,rfl⟩ := h
  obtain ⟨e,f,rfl,rfl⟩ := k
  rw [Dye.tensor_act,tensor_line]
  exact ⟨σ.prodCongr e,_,rfl,rfl⟩

section
open Chip
variable [Polished S.X] [Cell.ExactTheory]

lemma reg (h : Decor a b m) (x : Chip S A ι) :
    (map m x).Reg ↔ x.Reg := by
  obtain ⟨σ,g,rfl,-⟩ := h
  exact reg_line σ g x

lemma deg (h : Decor a b m) (x : Chip S A ι) :
    deg b (map m x) = deg a x := by
  obtain ⟨σ,g,rfl,rfl⟩ := h
  exact deg_line σ g a x

end

variable [∀ v, Polished (S.Y v)]

lemma pack {D : Type*} {I K : D → Type} [∀ p, Fintype (I p)] [∀ p, Fintype (K p)]
    {e : ∀ p, I p → ι} {f : ∀ p, K p → κ}
    (he : Divides e) (hf : Divides f)
    (h : ∀ p, ∃ x y n, Dye.Part (e p) x a ∧ Dye.Part (f p) y b ∧ Decor x y n ∧
      m * fwd A (e p) = fwd A (f p) * n) : Decor a b m := by
  choose x y n hx hy hn hm using h
  unfold Decor at hn
  choose σ g hs hg using hn
  obtain ⟨t,ht⟩ := he.exists_equiv hf σ
  obtain ⟨u,hu⟩ := he.exists_stitch _ g
  refine ⟨t,u,?_,?_⟩
  · apply eq_of_cover he
    intro p
    rw [hm p,← hs p]
    exact line_col (σ p) t (g p) u (ht p) (hu p)
  apply Dye.test_eq
  intro j
  obtain ⟨p,i,rfl⟩ := hf.cover j
  refine ⟨_,_,f p,y p,⟨i,rfl⟩,?_,hy p⟩
  rw [← hg p]
  exact (hx p).act (σ p) t (g p) u _ (ht p) (hu p)

lemma pair {σ ς : Type} [Fintype σ] [Fintype ς]
    {l : ι → σ} {r : τ → σ} {l' : κ → ς} {r' : υ → ς}
    (p : Fork l r) (q : Fork l' r')
    (h : Decor a b m) {c : Dye S A τ} {d : Dye S A υ} {n} (k : Decor c d n)
    (w : Wire A σ ς)
    (wl : w * fwd A l = fwd A l' * m)
    (wr : w * fwd A r = fwd A r' * n) :
    Decor (Dye.pair p a c) (Dye.pair q b d) w := by
  apply pack p.divides q.divides
  rintro (_|_)
  · exact ⟨a,b,m,Dye.pair_left p a c,Dye.pair_left q b d,h,wl⟩
  · exact ⟨c,d,n,Dye.pair_right p a c,Dye.pair_right q b d,k,wr⟩

open Chip in
lemma deg_graph [Polished S.X] [Cell.ExactTheory]
    (h : Decor a b m) {l : ι → τ} {r : κ → τ} (q : Fork l r)
    {x : Chip S A ι} (hx : x.Reg) :
    Chip.deg (Dye.pair q a b) (map (fwd A l + fwd A r * m) x) = Chip.deg a x := by
  classical
  let L : ι → ι ⊕ ι := Sum.inl
  let R : ι → ι ⊕ ι := Sum.inr
  have p : Fork L R := Fork.sum
  let w := fwd A l * back A L + (fwd A r * m) * back A R
  have wl : w * fwd A L = fwd A l * (1 : Wire A ι ι) := by
    unfold w
    rw [Matrix.add_mul,Matrix.mul_assoc,p.ll,Matrix.mul_assoc,p.rl,Matrix.mul_zero,add_zero]
  have wr : w * fwd A R = fwd A r * m := by
    unfold w
    rw [Matrix.add_mul,Matrix.mul_assoc,p.lr,Matrix.mul_zero,zero_add,
      Matrix.mul_assoc _ (back A R),p.rr,Matrix.mul_one]
  have hw := pair p q (one a) h w wl wr
  rw [Matrix.mul_one] at wl
  rw [← wl,← wr,← Matrix.mul_add,Chip.map_mul,hw.deg,deg_diagonal p a hx]

omit [∀ v, Polished (S.Y v)] [Fintype τ] [Fintype κ] in
private lemma fwd_inj (e f : τ → κ) (h : fwd A e = fwd A f) (i : τ) :
    e i = f i := by
  classical
  by_contra k
  have := Matrix.ext_iff.mpr h (e i) i
  simp [fwd_apply,k] at this

omit [∀ v, Polished (S.Y v)] in
private lemma fwd_bij [DecidableEq ι] [DecidableEq κ]
    (e : ι → κ) (n : Wire A κ ι) (l : n * fwd A e = 1) (r : fwd A e * n = 1) :
    Function.Bijective e := by
  constructor
  · intro i j k
    by_contra ne
    have a := Matrix.ext_iff.mpr l i i
    have b := Matrix.ext_iff.mpr l i j
    simp [k,ne] at a b
    exact one_ne_zero (a.symm.trans b)
  intro j
  by_contra! h
  have := Matrix.ext_iff.mpr r j j
  simp [Matrix.mul_apply, fwd_apply, fun i => (h i).symm] at this

theorem test_plain [DecidableEq ι] [DecidableEq κ]
    (iso : ∃ n : Wire A κ ι, n * m = 1 ∧ m * n = 1)
    (h : ∀ i, ∃ (τ : Type) (_ : Fintype τ) (e : τ → ι) (f : τ → κ)
      (x : Dye S A τ), i ∈ Set.range e ∧ Dye.Part e x a ∧ Dye.Part f x b ∧
      m * fwd A e = fwd A f) : Decor a b m := by
  have col (i) : ∃ j, ∀ k, m k i = if k = j then 1 else 0 := by
    obtain ⟨_,_,e,f,_,⟨i,rfl⟩,_,_,t⟩ := h i
    exact ⟨f i,fun k => by rw [← mul_fwd m e, t, fwd_apply]⟩
  choose s hs using col
  have w : m = fwd A s := Matrix.ext fun _ i => by rw [hs, fwd_apply]
  subst m
  obtain ⟨n,l,r⟩ := iso
  let σ := Equiv.ofBijective s (fwd_bij s n l r)
  refine ⟨σ,fun _ => S.F.id A, rfl, ?_⟩
  change Dye.perm σ a = b
  apply Dye.test_eq
  intro j
  obtain ⟨i,rfl⟩ := σ.surjective j
  obtain ⟨_,_,e,f,x,⟨i,rfl⟩,p,q,t⟩ := h i
  rw [fwd_comp] at t
  have : (fun i => σ (e i)) = f := funext (fwd_inj _ _ t)
  subst f
  exact ⟨_,_,_,x,⟨i,rfl⟩,p.trans (Dye.part_perm σ a),q⟩

end Decor
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingDecor

/- C03.Casting.Structural -/
noncomputable section FromC03CastingStructural

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

namespace Loom

variable {c : Loom} {A B C D : c.studio.Obj} {f : c.studio.Hom A B}

lemma congr_app {g} (e : f = g) (a) : f a = g a := by rw [e]

def Trim (f : c.studio.Hom A B) :=
  ∀ a, Decor (A.pal a) (B.pal a) (f a)

open Wire

def Plain (f : c.studio.Hom A B) :=
  ∀ (a) (i : A.shape.Slot a),
    ∃ (τ : Type) (_ : Fintype τ) (l : τ → A.shape.Slot a) (r : τ → B.shape.Slot a)
      (x : Dye c.S (c.g.R a) τ), i ∈ Set.range l ∧
      Dye.Part l x (A.pal a) ∧ Dye.Part r x (B.pal a) ∧
      f a * fwd _ l = fwd _ r

namespace Plain

lemma trim (p : Plain f) (h : c.studio.IsIso f) : Trim f :=
  fun a => Decor.test_plain ⟨h.inv a,congr_app h.inv_comp a,congr_app h.comp_inv a⟩ (p a)

lemma identity (A : c.studio.Obj) : Plain (c.studio.id A) :=
  fun _ i => ⟨_,_,_,_,_,⟨i,rfl⟩,Dye.part_refl _,Dye.part_refl _,Matrix.one_mul _⟩

lemma into_left (p : Plain f) (C : c.studio.Obj) :
    Plain (c.studio.comp (c.studio.inl B C) f) := by
  intro a i
  obtain ⟨_,_,l,r,x,h,hl,hr,e⟩ := p a i
  refine ⟨_,_,l,_,x,h,hl,hr.trans (Dye.pair_left (B.shape.fork C.shape a) _ _),?_⟩
  exact (Matrix.mul_assoc ..).trans ((congrArg (_ * ·) e).trans (fwd_comp ..))

lemma inl (B C : c.studio.Obj) : Plain (c.studio.inl B C) := by
  simpa only [Builder.Preadd.comp_id] using (identity B).into_left C

lemma into_right (p : Plain f) (C : c.studio.Obj) :
    Plain (c.studio.comp (c.studio.inr C B) f) := by
  intro a i
  obtain ⟨_,_,l,r,x,h,hl,hr,e⟩ := p a i
  refine ⟨_,_,l,_,x,h,hl,hr.trans (Dye.pair_right (C.shape.fork B.shape a) _ _),?_⟩
  exact (Matrix.mul_assoc ..).trans ((congrArg (_ * ·) e).trans (fwd_comp ..))

lemma inr (C B : c.studio.Obj) : Plain (c.studio.inr C B) := by
  simpa only [Builder.Preadd.comp_id] using (identity B).into_right C

lemma copair {u : c.studio.Hom A C} {v : c.studio.Hom B C} (p : Plain u) (q : Plain v) :
    Plain (c.studio.copair u v) := by
  intro a i
  rcases (A.shape.fork B.shape a).cover i with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · obtain ⟨_,_,l,r,x,⟨i,rfl⟩,hl,hr,e⟩ := p a i
    refine ⟨_,_,_,r,x,⟨i,rfl⟩,hl.trans (Dye.pair_left (A.shape.fork B.shape a) _ _),hr,?_⟩
    erw [← fwd_comp l (A.shape.inl B.shape a), ← Matrix.mul_assoc]
    exact (congrArg (· * _) (congr_app (c.studio.copair_inl u v) a)).trans e
  · obtain ⟨_,_,l,r,x,⟨i,rfl⟩,hl,hr,e⟩ := q a i
    refine ⟨_,_,_,r,x,⟨i,rfl⟩,hl.trans (Dye.pair_right (A.shape.fork B.shape a) _ _),hr,?_⟩
    erw [← fwd_comp l (A.shape.inr B.shape a), ← Matrix.mul_assoc]
    exact (congrArg (· * _) (congr_app (c.studio.copair_inr u v) a)).trans e

lemma tensor {g : c.studio.Hom C D} (p : Plain f) (q : Plain g) :
    Plain (c.studio.tensor f g) := by
  intro d i
  obtain ⟨a,b,h,i,j,rfl⟩ := A.shape.cat_cover C.shape i
  obtain ⟨_,_,l,r,x,⟨i,rfl⟩,hl,hr,e⟩ := p a i
  obtain ⟨_,_,s,t,y,⟨j,rfl⟩,hs,ht,e'⟩ := q b j
  refine ⟨_,_,_,_,_,⟨(i,j),rfl⟩,
    (hl.tensor (c.g.zip h) hs).trans (Palette.part A.pal C.pal h),
    (hr.tensor (c.g.zip h) ht).trans (Palette.part B.pal D.pal h),?_⟩
  change Ribbon.tensor f g d * fwd _ (fun v => A.shape.cat C.shape h (Prod.map l s v)) =
    fwd _ (fun v => B.shape.cat D.shape h (Prod.map r t v))
  erw [← fwd_comp,← Matrix.mul_assoc,(Ribbon.sec f g h).col,
    Matrix.mul_assoc,← tensor_fwd (c.g.zip h),← tensor_mul,e,e',tensor_fwd,fwd_comp]

end Plain

namespace Trim

lemma tensor {g : c.studio.Hom C D} (h : Trim f) (k : Trim g) :
    Trim (c.studio.tensor f g) := by
  intro d
  refine Decor.pack (A.shape.divides C.shape d) (B.shape.divides D.shape d) ?_
  rintro ⟨⟨a,b⟩,p⟩
  exact ⟨_,_,_,Palette.part A.pal C.pal p,Palette.part B.pal D.pal p,
    (h a).tensor (c.g.zip p) (k b),(Ribbon.sec f g p).col⟩

lemma plusMap {g : c.studio.Hom C D} (h : Trim f) (k : Trim g) :
    Trim (c.studio.plusMap f g) :=
  fun a => Decor.pair (A.shape.fork C.shape a) (B.shape.fork D.shape a) (h a) (k a) _
    (congr_app (c.studio.plusMap_inl f g) a)
    (congr_app (c.studio.plusMap_inr f g) a)

section
variable (A B C : c.studio.Obj)

lemma identity : Trim (c.studio.id A) :=
  fun _ => Decor.one _

lemma braid : Trim (c.studio.braid A B) := by
  intro d
  refine Decor.pack (A.shape.divides B.shape d) (A.shape.revDiv B.shape d) ?_
  rintro ⟨⟨a,b⟩,p⟩
  exact ⟨_,_,_,Palette.part A.pal B.pal p,Palette.part B.pal A.pal (Grading.rev p),
    ⟨Equiv.prodComm ..,fun _ => c.g.twist p,rfl,Dye.tensor_swap ..⟩,
    (Ribbon.braid_sec A.shape B.shape p).col⟩

open Plain

lemma flip : Trim (c.studio.flip A B) :=
  (copair (inr B A) (inl B A)).trim (c.studio.flip_iso A B)

lemma plusAssoc : Trim (c.studio.plusAssoc A B C) :=
  (copair (copair (inl A _) ((inl B C).into_right A))
    ((inr B C).into_right A)).trim (c.studio.plusAssoc_iso A B C)

lemma tailFlip : Trim (c.studio.tailFlip A B C) :=
  (Trim.identity A).plusMap (flip B C)

lemma disLeft : Trim (c.studio.disLeft A B C) :=
  (copair ((Plain.identity A).tensor (inl B C))
    ((Plain.identity A).tensor (inr B C))).trim (c.studio.disLeft_iso A B C)

lemma disRight : Trim (c.studio.disRight A B C) :=
  (copair ((inl A B).tensor (Plain.identity C))
    ((inr A B).tensor (Plain.identity C))).trim (c.studio.disRight_iso A B C)

end
end Trim

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]

open Ledger

lemma Trim.reg (h : Trim f) (x : c.carpet.Cut A) :
    c.carpet.Reg (c.carpet.map f x) ↔ c.carpet.Reg x :=
  forall_congr' fun a => (h a).reg (x a)

lemma Trim.deg (h : Trim f) (x : c.carpet.Cut A) :
    c.carpet.deg (c.carpet.map f x) = c.carpet.deg x :=
  (tally_deg B.pal (Ledger.map f x)).same (tally_deg A.pal x)
    (fun a => (h a).deg (x a))

lemma Trim.move (h : Trim f) : c.carpet.Move f 0 where
  reg := h.reg
  lip _ _ := by simp [h.deg]

lemma Trim.integral (h : Trim f) : c.carpet.Integral f where
  reg := reg_graph f
  le := by
    have e : c.studio.pair (c.studio.id A) f =
        c.studio.inl A B + c.studio.comp (c.studio.inr A B) f := by
      rw [Builder.Preadd.pair, c.studio.comp_id]
    rw [Carpet.graph,e]
    exact ge_of_eq <|
      (tally_deg (Palette.pair A.pal B.pal)
        (Ledger.map (Ribbon.inl A.shape B.shape + (Ribbon.inr A.shape B.shape).comp f) ⊤)).same
        (tally_deg A.pal ⊤) (fun a => (h a).deg_graph (A.shape.fork B.shape a) Chip.reg_top)

lemma standard (c : Loom) : c.carpet.Standard where
  id A := (Trim.identity A).integral
  flip A B := (Trim.flip A B).integral
  plusAssoc A B C := (Trim.plusAssoc A B C).integral
  tailFlip A B C := (Trim.tailFlip A B C).integral
  braid A B := (Trim.braid A B).integral
  disLeft A B C := (Trim.disLeft A B C).integral
  disRight A B C := (Trim.disRight A B C).integral

lemma plus_apply (x : c.carpet.Cut A) (y : c.carpet.Cut B) (a) :
    c.carpet.plus x y a = Chip.pair (A.shape.fork B.shape a) (x a) (y a) :=
  (Chip.pair_eq _ _ _).symm

lemma plus_reg (x : c.carpet.Cut A) (y : c.carpet.Cut B) :
    c.carpet.Reg (c.carpet.plus x y) ↔ c.carpet.Reg x ∧ c.carpet.Reg y := by
  change (∀ a, (c.carpet.plus x y a).Reg) ↔ _
  simp only [plus_apply]
  exact (forall_congr' fun a => Chip.reg_pair (A.shape.fork B.shape a) (x a) (y a)).trans forall_and

lemma plus_deg {x : c.carpet.Cut A} {y : c.carpet.Cut B}
    (hx : c.carpet.Reg x) (hy : c.carpet.Reg y) :
    c.carpet.deg (c.carpet.plus x y) = c.carpet.deg x + c.carpet.deg y := by
  refine (tally_deg (Palette.pair A.pal B.pal) (c.carpet.plus x y)).same
    ((tally_deg A.pal x).add (tally_deg B.pal y)) ?_
  intro a
  rw [plus_apply]
  exact Chip.deg_pair _ _ _ (hx a) (hy a)

lemma split_of_trim {u : c.studio.Hom A C} {v : c.studio.Hom B C}
    (h : Trim (c.studio.copair u v)) :
    c.carpet.Split u v := by
  have e (x y) :
      c.carpet.block u v x y = c.carpet.map (c.studio.copair u v) (c.carpet.plus x y) := by
    have gc : GaloisConnection (c.carpet.map (c.studio.copair u v))
        (c.carpet.comap (c.studio.copair u v)) :=
      c.carpet.gc _
    unfold Carpet.plus Carpet.block
    rw [gc.l_sup,← c.carpet.map_comp,← c.carpet.map_comp,
      c.studio.copair_inl,c.studio.copair_inr]
  constructor
  · intro x y
    rw [e,h.reg,plus_reg]
  · intro x y hx hy
    rw [e,h.deg,plus_deg hx hy]

lemma sym (c : Loom) : c.carpet.Sym where
  split_ctx H A B := split_of_trim (Trim.disLeft H A B)
  braid_ctx H A B := ((Trim.identity H).tensor (Trim.braid A B)).move

end Loom
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingStructural

/- C03.Casting.Variation -/
noncomputable section FromC03CastingVariation

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
open Filter

namespace Palette

lemma rare (p : Palette X) : ∀ᶠ v in cofinite, p.layer v = 0 := by
  filter_upwards [eventually_all.mpr fun a : X.live => (p a).rare] with v h
  funext a
  rcases isEmpty_or_nonempty (X.Slot a) with e|e
  · exact Subsingleton.elim ..
  · exact h ⟨a,(X.mem_live a).mpr e⟩

def Near (p q : Palette X) (t : c.P → ℝ) :=
  (∀ v a, q.layer v a ≤ (p.layer v a).slide (t v)) ∧
  (∀ v a, p.layer v a ≤ (q.layer v a).slide (t v))

lemma near (p q : Palette X) :
    ∃ t, Near p q t ∧ Set.Finite {v | t v ≠ 0} ∧ ∀ v, 0 ≤ t v := by
  have k (v) : ∃ r : ℝ, 0 ≤ r ∧
      (p.layer v = q.layer v → r = 0) ∧
      ∀ a, q.layer v a ≤ (p.layer v a).slide r ∧ p.layer v a ≤ (q.layer v a).slide r := by
    by_cases e : p.layer v = q.layer v
    · exact ⟨0,le_rfl,fun _ => rfl,by simp [e]⟩
    obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop 0).and (eventually_all.mpr fun a : X.live =>
      (Tile.slide_large (q.layer v a) (p.layer v a)).and
        (Tile.slide_large (p.layer v a) (q.layer v a)))).exists
    refine ⟨r,hr,fun h => (e h).elim,fun a => ?_⟩
    rcases isEmpty_or_nonempty (X.Slot a) with i|i
    · exact ⟨(Subsingleton.elim ..).le,(Subsingleton.elim ..).le⟩
    · exact h ⟨a,(X.mem_live a).mpr i⟩
  choose t ht tv h using k
  refine ⟨t,⟨fun v a => (h v a).1,fun v a => (h v a).2⟩,?_,ht⟩
  change ∀ᶠ v in cofinite, t v = 0
  filter_upwards [rare p, rare q] with v a b
  exact tv v (a.trans b.symm)

lemma Near.tensor {p q : Palette Y} {t} (h : Near p q t) (r : Palette X) :
    Near (tensor r p) (tensor r q) t :=
  ⟨fun v => Tiling.slide_mono (made _ _ v) (made _ _ v) (h.1 v),
   fun v => Tiling.slide_mono (made _ _ v) (made _ _ v) (h.2 v)⟩

open Ledger in
lemma Near.bound {p q : Palette X} {t} (h : Near p q t)
    (ht : Set.Finite {v | t v ≠ 0}) (x y : Ledger X) :
    |(deg q x - deg p x) - (deg q y - deg p y)| ≤
      (∑ᶠ v, c.ν v * t v) * d1 x y := by
  have a : x ⊓ y ≤ x := inf_le_left
  have b : x ⊓ y ≤ y := inf_le_right
  rw [d1_eq,gap_eq,gap_eq,inf_comm y,mul_add,abs_le]
  constructor
  · linarith only [deg_inc_le ht h.2 a,deg_inc_le ht h.1 b]
  · linarith only [deg_inc_le ht h.1 a,deg_inc_le ht h.2 b]

open Ledger in
theorem uniform (p q : Palette X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y (r : Palette Y) (x y : Ledger (Y*X)),
      |(deg (tensor r q) x - deg (tensor r p) x) -
        (deg (tensor r q) y - deg (tensor r p) y)| ≤ C * d1 x y := by
  obtain ⟨t,h,f,u⟩ := near p q
  exact ⟨_,finsum_nonneg fun v => mul_nonneg (c.S.pos v).le (u v),
    fun _ r => (h.tensor r).bound f⟩

def single (v : c.P) (z : Tiling (c.S.Y v) X) : Palette X :=
  fun a => Dye.single v (z a)

@[simp] lemma single_zero (v : c.P) : single v 0 = (0 : Palette X) :=
  funext fun _ => Dye.single_zero _

lemma single_mono {v : c.P} {z w : Tiling (c.S.Y v) X} (h : z ≤ w) :
    single v z ≤ single v w :=
  fun a => Dye.single_mono (h a)

@[simp] lemma layer_single (v : c.P) (z : Tiling (c.S.Y v) X) :
    (single v z).layer v = z := funext fun _ => Dye.hue_single ..

lemma layer_single_ne {v w : c.P} (h : w ≠ v) (z : Tiling (c.S.Y v) X) :
    (single v z).layer w = 0 := funext fun _ => Dye.hue_single_ne h _

def line (X : Shape c) (v : c.P) (s : ℝ) : Palette X :=
  single v fun _ => Tile.flat s

@[simp] lemma line_zero (X : Shape c) (v) : line X v 0 = 0 := by
  unfold line
  simp only [Tile.flat_zero]
  exact single_zero _

lemma line_mono (X : Shape c) (v) {s t} (h : s ≤ t) :
    line X v s ≤ line X v t :=
  single_mono fun _ => Tile.flat_mono h

lemma line_add (X Y : Shape c) (v) (s t : ℝ) :
    tensor (line X v s) (line Y v t) = line (X*Y) v (s+t) := by
  apply ext_layer
  intro w
  apply congrFun
  refine (made _ _ w).unique ?_
  unfold line
  by_cases h : w = v
  · subst w
    rw [layer_single,layer_single,layer_single]
    exact Tiling.flat ..
  rw [layer_single_ne h,layer_single_ne h,layer_single_ne h]
  exact Tiling.zero

lemma layer_pair {v : c.P} {p p' : Palette X} {q q' : Palette Y}
    (h : p.layer v = p'.layer v) (k : q.layer v = q'.layer v) :
    (pair p q).layer v = (pair p' q').layer v :=
  funext fun a => Dye.pair_hue _ (congrFun h a) (congrFun k a)

end Palette

namespace Chip
variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A : S.F} {ι : Type} [Fintype ι]

lemma deg_single (v : P) (z : Tile (S.Y v) A ι) (x : Chip S A ι) (h) :
    deg (Dye.single v z) x - deg 0 x =
      Fintype.card ι * (ν v * charge (S.R v) (x.tile.row h) (z.row h)) := by
  rw [deg_eq _ _ h,deg_eq _ _ h,← mul_sub,Stage.val,Stage.val,
    sub_sub_sub_cancel_right,Dye.ref_zero,S.prize_zero,sub_zero,
    Stage.prize,finsum_eq_single _ v]
  · rw [Dye.ref,Dye.hue_single]
  · intro w ne
    rw [Dye.ref,Dye.hue_single_ne ne,Tile.row_zero,(S.solar w).charge_zero_right,mul_zero]

lemma deg_flat (v : P) (s : ℝ) (x : Chip S A ι) :
    deg (Dye.single v (Tile.flat s)) x - deg 0 x =
      (ν v * s) * x.mass := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [deg_empty,mass_empty]
  | inr h =>
    rw [deg_single _ _ _ h,mass_eq x h,Tile.row_flat,anchor,
      (S.solar v).charge_shift_right,(S.solar v).charge_zero_right]
    ring

end Chip

namespace Ledger

lemma deg_line (v : c.P) (s : ℝ) (x : Ledger X) :
    deg (Palette.line X v s) x - deg 0 x = (c.ν v * s) * len x :=
  ((tally_deg _ x).sub (tally_deg 0 x)).same ((tally_len x).scale _)
    (fun _ => Chip.deg_flat ..)

open Palette in
lemma indep_pair {v w : c.P} (h : v ≠ w) (s t : ℝ) (x : Ledger (X.plus Y)) :
    deg (Palette.pair (line X v s) (line Y w t)) x - deg 0 x =
      (deg (Palette.pair (line X v s) 0) x - deg 0 x) +
      (deg (Palette.pair 0 (line Y w t)) x - deg 0 x) := by
  suffices deg (Palette.pair (line X v s) (line Y w t)) x + deg 0 x =
      deg (Palette.pair (line X v s) 0) x + deg (Palette.pair 0 (line Y w t)) x by
    linarith only [this]
  rw [← pair_zero (X := X) (Y := Y)]
  refine deg_indep _ _ _ _ ?_ x
  intro u
  rcases ne_or_eq u w with k|rfl
  · have e : (line Y w t).layer u = (0 : Palette Y).layer u := layer_single_ne k _
    exact .inl ⟨layer_pair rfl e,layer_pair rfl e.symm⟩
  · have e : (line X v s).layer u = (0 : Palette X).layer u := layer_single_ne h.symm _
    exact .inr ⟨layer_pair e rfl,layer_pair e.symm rfl⟩

end Ledger
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingVariation

/- C03.Casting.Pattern -/
noncomputable section FromC03CastingPattern

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting

open Conjectures.Bsd.SeedC03.HeckeWeil AR G

variable {U : Studio}

structure Twin (A : U.Obj) where
  B : U.Obj
  f : U.Hom A B
  iso : U.IsIso f

namespace Twin

lemma ext {A : U.Obj} {x y : Twin A} (e : x.B = y.B) (h : HEq x.f y.f) : x = y := by
  cases x
  cases y
  simp only [Twin.mk.injEq]
  exact ⟨e, h⟩

def same (A : U.Obj) : Twin A :=
  ⟨A, U.id A, U.id_iso A⟩

def twist {A : U.Obj} (L : Twin (1 : U.Obj)) (X : Twin A) : Twin A where
  B := L.B * X.B
  f := U.comp (U.tensor L.f X.f) (U.transport (one_mul A).symm)
  iso := (L.iso.tensor X.iso).comp (U.transport_iso _)

variable (P : Carpet U) {A : U.Obj}

def Below (X Y : Twin A) : Prop :=
  ∃ g, P.Integral g ∧ U.comp g X.f = Y.f

def diff {A' : U.Obj} (X : Twin A) (Y : Twin A') (x : P.Cut (U.plus A A')) : ℝ :=
  P.deg (P.map (U.plusMap X.f Y.f) x) - P.deg x

end Twin

variable (P : Carpet U) {We : Type}

structure Drawing (ν : We → ℝ) where
  N : U.Obj → Prop
  input : P.Input N
  standard : P.Standard
  wires {A B} : N A → N B → ∀ f : U.Hom A B, P.Integral f

  scale (t : ℝ) : 0 < t → ∃ A B, N A ∧ N B ∧ P.rk A = t ∧ A * B = 1

  sca (B : U.Obj) : ℚ → U.Hom B B
  sca_add (B x y) : sca B (x + y) = sca B x + sca B y
  sca_mul (B x y) : sca B (x * y) = U.comp (sca B x) (sca B y)
  sca_one (B) : sca B 1 = U.id B

  line : We → ℝ → Twin (1 : U.Obj)
  zero (v) : line v 0 = Twin.same 1
  add (v t s) : line v (t + s) = (line v t).twist (line v s)
  mono (v) {t s} : t ≤ s → Twin.Below P (line v t) (line v s)
  total (v t) : P.total (line v t).B = ν v * t
  glide (v w t s) : ∃ k, P.Glide (U.plusMap (line v t).f (line w s).f) k

  indep (v w : We) (t s : ℝ) (h : v ≠ w) {x} : P.Reg x →
    Twin.diff P (line v t) (line w s) x =
      Twin.diff P (line v t) (line w 0) x + Twin.diff P (line v 0) (line w s) x

variable {P} {ν : We → ℝ} (S : Stage ν) (D : Drawing P ν)

structure Stamp (A : S.F) (B : U.Obj) where
  neutral : D.N B
  cut : S.X A → P.Cut B
  len_cut {x} : IsInd x → len (cut x) = P.rk B * len x
  cut_zero : cut 0 = ⊥
  cut_one : cut (anchor 1) = ⊤
  cut_inf {x y} : IsInd x → IsInd y → cut (x ⊓ y) = cut x ⊓ cut y
  cut_sup {x y} : IsInd x → IsInd y → cut (x ⊔ y) = cut x ⊔ cut y
  reg {x} : IsInd x → S.h x ≠ ⊤ → P.Reg (cut x)
  deg {x} : IsInd x → S.h x ≠ ⊤ →
    P.deg (cut x) = -(P.rk B * (S.h x).untopD 0)
  form (v t) : 0 ≤ t → ∀ z : S.Y v A, InCap 0 t z →
    ∃ T k, Twin.Below P (.same B) T ∧
      Twin.Below P T ((D.line v t).twist (.same B)) ∧
      P.Glide T.f k ∧ ∀ x, IsInd x → S.h x ≠ ⊤ →
        P.deg (P.map T.f (cut x)) - P.deg (cut x) = ν v * P.rk B * charge (S.R v) x z

structure Column (B : U.Obj) (I : Slots) where
  C : U.Obj
  inc : I → U.Hom B C
  pr : I → U.Hom C B
  pr_inc (i) : U.comp (pr i) (inc i) = U.id B
  pr_inc_ne (i j) : i ≠ j → U.comp (pr i) (inc j) = 0
  sum : ∑ i, U.comp (inc i) (pr i) = U.id C

structure Panel (A : S.F) (B : U.Obj) where
  raw : Stamp S D A B
  col (I : Slots) : Column B I
  slots (I : Slots) : Stamp S D ((Frame.box _ (S.F.copy I) A)) (col I).C
  act : ((Frame.Gate _ A A)) → U.Hom B B
  act_id : act (S.F.id A) = U.id B
  act_seq (g h) : act ((Frame.seq _ g h)) = U.comp (act h) (act g)
  raw_act (g : (Frame.Gate _ A A)) {x} : IsInd x →
    raw.cut ((Web.act _ g x)) = P.map (act g) (raw.cut x)
  cut_ctrl (I : Slots) (g : I → ((Frame.Gate _ A A))) :
    ∃ f, (∀ i, U.comp f ((col I).inc i) = U.comp ((col I).inc i) (act (g i))) ∧
      ∀ x, IsInd x →
        (slots I).cut ((Web.act _ (S.F.ctrl I g) x)) = P.map f ((slots I).cut x)
  cut_mix (I : Slots) [DecidableEq I] (g : I.GLQ) :
    ∃ f, (∀ i j, U.comp ((col I).pr i) (U.comp f ((col I).inc j)) =
          D.sca B (g (Pi.single j 1) i)) ∧
      ∀ x, IsInd x → (slots I).cut (mix I g x) = P.map f ((slots I).cut x)
  cut_perm (I J : Slots) (e : I ≃ J) :
    ∃ f, (∀ i, U.comp f ((col I).inc i) = (col J).inc (e i)) ∧
      ∀ x, IsInd x →
        (slots J).cut ((Web.act _ (S.F.rowsPerm A I J e) x)) = P.map f ((slots I).cut x)
  raw_stack (I : Slots) {x} : (∀ i, IsInd (x i)) →
    (slots I).cut (G.stack I x) =
      Finset.univ.sup (fun i => P.map ((col I).inc i) (raw.cut (x i)))
  cut_stack (K I : Slots) :
    ∃ f : K → _, (∀ k i, U.comp (f k) ((col I).inc i) = (col (K.prod I)).inc (k, i)) ∧
      ∀ x, (∀ k, IsInd (x k)) →
        (slots (K.prod I)).cut ((Web.act _ (S.F.rowsFuse A K I) (G.stack K x))) =
          Finset.univ.sup (fun k => P.map (f k) ((slots I).cut (x k)))

structure Series (A : S.F) where
  B : ℕ → U.Obj
  panel (n : ℕ) : Panel S D (powReg A n) (B n)
  one : B 0 = 1
  mul (n m k) : n + m = k → B n * B m = B k
  rk : P.rk (B 1) = 1

  act_par (n m k : ℕ) (e : n + m = k) (g h) :
    U.comp ((panel k).act
        ((Frame.seq _ (Frame.inv _ (powGlue A n m k e)) (Frame.seq _ (Frame.par _ g h) (powGlue A n m k e)))))
        (U.transport (mul n m k e)) =
      U.comp (U.transport (mul n m k e)) (U.tensor ((panel n).act g) ((panel m).act h))

  act_swap (n m k : ℕ) (e : n + m = k) :
    let e' : m + n = k := (Nat.add_comm ..).trans e
    U.comp ((panel k).act
        ((Frame.seq _ (Frame.inv _ (powGlue A n m k e)) (Frame.seq _ (S.F.swap _ _) (powGlue A m n k e')))))
        (U.transport (mul n m k e)) =
      U.comp (U.transport (mul m n k e')) (U.braid (B n) (B m))

  raw_right (n m k : ℕ) (e : n + m = k) {x} : IsInd x →
    (panel k).raw.cut ((Web.act _ (powGlue A n m k e) (((Web.ten _ x 0))))) =
      P.map (U.transport (mul n m k e)) (P.right ((panel n).raw.cut x) (B m))

  cut_right (I : Slots) (n m k : ℕ) (e : n + m = k) :
    ∃ f, (∀ i, U.comp (((panel k).col I).pr i) f =
      U.comp (U.transport (mul n m k e)) (U.tensor (((panel n).col I).pr i) (U.id (B m)))) ∧
    ∀ x, IsInd x →
      ((panel k).slots I).cut (
        (Web.act _ (((Frame.seq _ (S.F.assoc _ _ _) (Frame.par _ (S.F.id (S.F.copy I)) (powGlue A n m k e))))) (((Web.ten _ x 0))))) =
      P.map f (P.right (((panel n).slots I).cut x) (B m))

structure Pattern : Prop where
  panel (A : S.F) : ∃ B, P.rk B = 1 ∧ Nonempty (Panel S D A B)
  series (A : S.F) : Nonempty (Series S D A)

class PatternTheory : Prop where
  produce {We : Type} {ν : We → ℝ} (S : Stage ν) (h : S.Refined) :
    ∃ (U : Studio) (P : Carpet U) (D : Drawing P ν), Pattern S D

end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingPattern

/- C03.Casting.Drawing -/
noncomputable section FromC03CastingDrawing

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

def Shape.blank (X : Shape c) : c.studio.Obj :=
  Symbol.blank X

lemma Shape.blank_mul (h : X * Y = Z) : X.blank * Y.blank = Z.blank :=
  (Symbol.blank_mul X Y).trans (congrArg Symbol.blank h)

namespace Palette

def obj (p : Palette X) : c.studio.Obj :=
  Symbol.mk X p

def link (p q : Palette X) : c.studio.Hom (obj p) (obj q) :=
  Ribbon.unit X

lemma link_iso (p q : Palette X) : c.studio.IsIso (link p q) :=
  ⟨link q p,Ribbon.unit_comp _,Ribbon.unit_comp _⟩

def twin (p : Palette X) : Twin X.blank :=
  ⟨obj p,link 0 p,link_iso 0 p⟩

lemma twin_zero : twin (0 : Palette X) = Twin.same X.blank := rfl

lemma twin_eq (p : Palette X) (t : Twin X.blank) (h : t.B = obj p)
    (e : t.f = Ribbon.cast (show X = t.B.shape from congrArg Symbol.shape h.symm)) :
    twin p = t := by
  rcases t with ⟨b,f,_⟩
  change b = obj p at h
  subst b
  apply Twin.ext
  · rfl
  exact heq_of_eq (e.trans Ribbon.cast_rfl).symm

lemma twist_line (X : Shape c) (v : c.P) (t s : ℝ) :
    twin (line X v (t+s)) =
      Twin.twist (twin (line 1 v t)) (twin (line X v s)) := by
  have h : obj (line 1 v t) * obj (line X v s) = obj (line X v (t+s)) :=
    (congrArg obj (line_add 1 X v t s)).trans
      (congrArg (fun Y => obj (line Y v (t+s))) (one_mul X))
  apply twin_eq _ _ h
  dsimp only [Twin.twist]
  rw [Loom.transport]
  change Ribbon.comp (Ribbon.tensor (.unit 1) (.unit X)) (.cast (one_mul X).symm) =
    Ribbon.cast (one_mul X).symm
  rw [Ribbon.tensor_unit,Ribbon.unit_comp]

lemma plus_link (p q : Palette X) (r s : Palette Y) :
    c.studio.plusMap (link p q) (link r s) = link (pair p r) (pair q s) :=
  c.studio.plusMap_id (obj p) (obj r)

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]

open Ledger

lemma glide (p q : Palette X) :
    ∃ k, c.carpet.Glide (link p q) k := by
  obtain ⟨k,h,u⟩ := uniform p q
  refine ⟨k,link_iso p q,h,fun H => ?_⟩
  have e : c.studio.whisker H (link p q) =
      link (tensor H.pal p) (tensor H.pal q) :=
    Ribbon.tensor_unit H.shape X
  rw [e]
  constructor
  · intro x
    change Reg (Ledger.map (.unit (H.shape * X)) x) ↔ Reg x
    erw [Ledger.map_unit]
    exact Iff.rfl
  intro x y _ _
  change |(deg (tensor H.pal q) (Ledger.map (.unit (H.shape * X)) x) - _) -
    (deg (tensor H.pal q) (Ledger.map (.unit (H.shape * X)) y) - _)| ≤ _
  erw [Ledger.map_unit, Ledger.map_unit]
  exact u _ _ x y

lemma below {p q : Palette X} (h : p ≤ q) :
    Twin.Below c.carpet (twin p) (twin q) := by
  refine ⟨link p q,⟨Loom.reg_graph _,?_⟩,Ribbon.unit_comp _⟩
  exact (c.standard.id (obj p)).le.trans <|
    deg_mono (pair_mono (show p ≤ p from le_rfl) h) _

lemma cost (p : Palette X) (x : Ledger X) :
    c.carpet.deg (c.carpet.map (twin p).f x) = deg p x :=
  congrArg (deg p) (Ledger.map_unit x)

lemma diff (p : Palette X) (q : Palette Y) (x : Ledger (X.plus Y)) :
    Twin.diff c.carpet (twin p) (twin q) x = deg (pair p q) x - deg 0 x := by
  change deg (pair p q)
    (Ledger.map (c.studio.plusMap (link 0 p) (link 0 q)) x) - deg (pair 0 0) x = _
  rw [plus_link]
  change deg (pair p q) (Ledger.map (.unit (X.plus Y)) x) - _ = _
  rw [Ledger.map_unit,pair_zero]

lemma total_line (v : c.P) (t : ℝ) :
    c.carpet.total (obj (line 1 v t)) = c.ν v * t := by
  have h : len (⊤ : Ledger (1 : Shape c)) = 1 := c.carpet.rk_one
  have e := deg_line v t (⊤ : Ledger (1 : Shape c))
  rw [h,mul_one,clean_top.deg,sub_zero] at e
  exact e

lemma indep {v w : c.P} (h : v ≠ w) (t s : ℝ) (x : Ledger (X.plus Y)) :
    Twin.diff c.carpet (twin (line X v t)) (twin (line Y w s)) x =
      Twin.diff c.carpet (twin (line X v t)) (twin (line Y w 0)) x +
        Twin.diff c.carpet (twin (line X v 0)) (twin (line Y w s)) x := by
  rw [diff,diff,diff,line_zero,line_zero]
  exact indep_pair h t s x

end Palette

namespace Loom

open Palette Ledger

def Bare (A : c.studio.Obj) := ∃ X : Shape c, X.blank = A

lemma bare (X : Shape c) : Bare X.blank := ⟨X,rfl⟩

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]

lemma neutral (X : Shape c) : c.carpet.Neutral X.blank where
  total := (clean_top (X := X)).deg
  nonpos := fun {_} _ => deg_nonpos _

lemma wires {A B : c.studio.Obj} (h : Bare A) (k : Bare B) (f : c.studio.Hom A B) :
    c.carpet.Integral f := by
  obtain ⟨X,rfl⟩ := h
  obtain ⟨Y,rfl⟩ := k
  refine ⟨reg_graph f,?_⟩
  rw [(neutral X).total]
  change 0 ≤ deg (Palette.pair (0 : Palette X) (0 : Palette Y)) _
  rw [pair_zero]
  exact (clean_graph f).deg.ge

lemma scale (c : Loom) (t : ℝ) (ht : 0 < t) :
    ∃ A B : c.studio.Obj, Bare A ∧ Bare B ∧ c.carpet.rk A = t ∧ A * B = 1 := by
  obtain ⟨a,b,e,w⟩ := c.g.scale t ht
  exact ⟨_,_,bare (Shape.dot a),bare (Shape.dot b),(rk_dot a).trans w,
    Shape.blank_mul (Shape.dot_mul e)⟩

variable [Stage.GridTheory]

lemma input (c : Loom) : c.carpet.Input Bare where
  toSym := c.sym
  toPure := c.isPure
  toGrid := c.grid
  reg_graph := reg_graph
  dense A := Ledger.dense (X := A.shape)
  one := bare 1
  mul := by
    rintro _ _ ⟨X,rfl⟩ ⟨Y,rfl⟩
    exact ⟨X*Y,(Shape.blank_mul rfl).symm⟩
  neutral := by rintro _ ⟨X,rfl⟩; exact neutral X
  vary A := ⟨_,bare A.shape,link A.pal 0,glide A.pal 0⟩

def drawing (c : Loom) : Drawing c.carpet c.ν where
  N := Bare
  input := c.input
  standard := c.standard
  wires := wires
  scale := c.scale
  sca B := Ribbon.scal B.shape
  sca_add _ _ _ := Ribbon.ext fun _ => add_smul ..
  sca_mul B x y := Ribbon.ext fun _ => by
    change (x*y) • _ = (x • (1 : Wire _ _ _)) * (y • (1 : Wire _ _ _))
    rw [mul_smul, Matrix.smul_mul, Matrix.one_mul]
  sca_one _ := Ribbon.ext fun _ => one_smul ..
  line v t := twin (line 1 v t)
  zero v := congrArg twin (line_zero 1 v)
  add := twist_line 1
  mono v _ _ h := below (line_mono 1 v h)
  total := total_line
  glide := by
    intro v w t s
    change ∃ k, c.carpet.Glide
      (c.studio.plusMap (link 0 (line 1 v t)) (link 0 (line 1 w s))) k
    rw [plus_link]
    exact glide _ _
  indep v w t s h {x} _ := indep (X := 1) (Y := 1) h t s x

lemma line_twist (X : Shape c) (v : c.P) (t : ℝ) :
    (c.drawing.line v t).twist (.same X.blank) = twin (line X v t) := by
  have h := twist_line X v t 0
  rw [line_zero,twin_zero,add_zero] at h
  exact h.symm

lemma form {p : Palette X} {v : c.P} {t : ℝ}
    (hl : 0 ≤ p) (hu : p ≤ line X v t) :
    ∃ k, Twin.Below c.carpet (.same X.blank) (twin p) ∧
      Twin.Below c.carpet (twin p) ((c.drawing.line v t).twist (.same X.blank)) ∧
      c.carpet.Glide (twin p).f k := by
  obtain ⟨k,h⟩ := glide 0 p
  rw [line_twist]
  exact ⟨k,below hl,below hu,h⟩

end Loom
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingDrawing
