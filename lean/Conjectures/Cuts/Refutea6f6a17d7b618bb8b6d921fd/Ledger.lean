import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Ribbon

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.Casting.Symbol -/
noncomputable section FromC03CastingSymbol

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

abbrev Tiling (W : Web c.S.F) [Lat W] (X : Shape c) :=
  (a : c.g.G) → Tile W (c.g.R a) (X.Slot a)

namespace Tiling

variable {W : Web c.S.F} [Lat W] [Blocks W]

def Made (x : Tiling W X) (y : Tiling W Y) (z : Tiling W (X*Y)) :=
  ∀ ⦃a b d⦄ (h : a * b = d), Tile.Part (X.cat Y h) (Tile.tensor (c.g.zip h) (x a) (y b)) (z d)

variable [Polished W]
  {x : Tiling W X} {y : Tiling W Y}

lemma Made.unique {z z' : Tiling W (X*Y)} (h : Made x y z) (k : Made x y z') :
    z = z' := by
  funext d
  apply Tile.test_eq
  intro u
  obtain ⟨a,b,p,i,j,rfl⟩ := X.cat_cover Y u
  exact ⟨_,_,_,_,⟨(i,j),rfl⟩,h p,k p⟩

lemma zero : Made (0 : Tiling W X) (0 : Tiling W Y) 0 := by
  intro a b d h
  simp only [Pi.zero_apply,Tile.tensor_zero]
  exact Tile.part_zero _ (X.cat_inj Y h)

lemma flat (s t : ℝ) :
    Made (W := W) (X := X) (Y := Y) (fun _ => Tile.flat s) (fun _ => Tile.flat t)
      (fun _ => Tile.flat (s+t)) := by
  intro a b d h
  rw [Tile.tensor_flat]
  exact Tile.part_flat _ (X.cat_inj Y h) _

lemma Made.left_unit {z : Tiling W (1*X)}
    (h : Made (0 : Tiling W 1) x z) (a) :
    Tile.perm (Shape.castSlot (one_mul X) a) (z a) = x a := by
  have p := ((Tile.part_unit_left c.g.start (c.g.zip (one_mul a)) (c.g.one_zip a)
    (x a) Shape.origin).trans (h (one_mul a))).trans
      (Tile.part_perm (Shape.castSlot (one_mul X) a) (z a))
  simp only [Shape.cast_one_cat] at p
  exact Tile.test_eq fun i => ⟨_,_,id,x a,⟨i,rfl⟩,p,Tile.part_refl (x a)⟩

lemma Made.right_unit {z : Tiling W (X*1)}
    (h : Made x (0 : Tiling W 1) z) (a) :
    Tile.perm (Shape.castSlot (mul_one X) a) (z a) = x a := by
  have p := ((Tile.part_unit_right c.g.start (c.g.zip (mul_one a)) (c.g.zip_one a)
    (x a) Shape.origin).trans (h (mul_one a))).trans
      (Tile.part_perm (Shape.castSlot (mul_one X) a) (z a))
  simp only [Shape.cast_cat_one] at p
  exact Tile.test_eq fun i => ⟨_,_,id,x a,⟨i,rfl⟩,p,Tile.part_refl (x a)⟩

lemma assoc {z : Tiling W Z} {s t u v}
    (hs : Made x y s) (ht : Made y z t)
    (hu : Made s z u) (hv : Made x t v)
    (d) :
    Tile.perm (Shape.castSlot (mul_assoc X Y Z) d) (u d) = v d := by
  apply Tile.test_eq
  intro k
  obtain ⟨a,e,w,i,jk,rfl⟩ := X.cat_cover (Y*Z) k
  obtain ⟨b,g,r,j,k,rfl⟩ := Y.cat_cover Z jk
  have p : a*b=a*b := rfl
  have q : a*b*g=d := by rw [mul_assoc,r,w]
  have lhs := ((((hs p).tensor (c.g.zip q) (Tile.part_refl (z g))).trans (hu q)).trans
    (Tile.part_perm (Shape.castSlot (mul_assoc X Y Z) d) (u d)))
  have rhs := ((Tile.part_refl (x a)).tensor (c.g.zip w) (ht r)).trans (hv w)
  rw [← Tile.tensor_assoc _ _ _ _ (c.g.zip_assoc p q r w)] at rhs
  have rhs' := (Tile.part_perm (Equiv.prodAssoc ..) _).trans rhs
  refine ⟨_,_,_,_,⟨((i,j),k),?_⟩,lhs,?_⟩
  · exact Shape.cast_cat_assoc X Y Z p q r w i j k
  · convert rhs' using 1
    funext h
    exact (Shape.cast_cat_assoc X Y Z p q r w h.1.1 h.1.2 h.2)

lemma slide_mono {z : Tiling W (X*Y)} {y' : Tiling W Y} {z' : Tiling W (X*Y)}
    (p : Made x y z) (q : Made x y' z') {s : ℝ}
    (h : ∀ b, y b ≤ (y' b).slide s) (d) :
    z d ≤ (z' d).slide s := by
  apply Tile.test
  intro k
  obtain ⟨a,b,r,i,j,rfl⟩ := X.cat_cover Y k
  refine ⟨_,_,_,_,_,⟨(i,j),rfl⟩,p r,(q r).slide_by s,?_⟩
  rw [← Tile.tensor_slide]
  exact Tile.tensor_mono _ le_rfl (h b)

end Tiling

abbrev Palette (X : Shape c) :=
  (a : c.g.G) → Dye c.S (c.g.R a) (X.Slot a)

namespace Palette

def layer (x : Palette X) (v : c.P) : Tiling (c.S.Y v) X := fun a => (x a).hue v

lemma ext_layer {x y : Palette X} (h : ∀ v a, x.layer v a = y.layer v a) : x = y :=
  funext fun _ => Dye.ext (funext fun v => h v _)

def pair (x : Palette X) (y : Palette Y) : Palette (X.plus Y) :=
  fun a => Dye.pair (X.fork Y a) (x a) (y a)

@[simp] lemma pair_zero : pair (0 : Palette X) (0 : Palette Y) = 0 :=
  funext fun _ => Dye.pair_zero _

lemma pair_mono {x x' : Palette X} {y y' : Palette Y} (hx : x ≤ x') (hy : y ≤ y') :
    pair x y ≤ pair x' y' := fun _ => Dye.pair_mono _ (hx _) (hy _)

def tensor (x : Palette X) (y : Palette Y) : Palette (X * Y) :=
  fun d => Dye.pack (X.divides Y d)
    (fun p => Dye.tensor (c.g.zip p.2) (x p.1.1) (y p.1.2))

lemma part (x : Palette X) (y : Palette Y) (h : a * b = d) :
    Dye.Part (X.cat Y h) (Dye.tensor (c.g.zip h) (x a) (y b)) (tensor x y d) :=
  Dye.part_pack (X.divides Y d)
    (fun p => Dye.tensor (c.g.zip p.2) (x p.1.1) (y p.1.2)) ⟨(a,b),h⟩

lemma made (x : Palette X) (y : Palette Y) (v) :
    Tiling.Made (x.layer v) (y.layer v) ((tensor x y).layer v) :=
  fun _ _ _ h => part x y h v

@[simp] lemma tensor_zero : tensor (0 : Palette X) (0 : Palette Y) = 0 :=
  ext_layer fun v a => congrFun ((made _ _ v).unique Tiling.zero) a

end Palette

structure Symbol (c : Loom) where
  shape : Shape c
  pal : Palette shape

namespace Symbol

def plus (x y : Symbol c) : Symbol c :=
  ⟨_,Palette.pair x.pal y.pal⟩

def blank (X : Shape c) : Symbol c := ⟨X,0⟩

instance : One (Symbol c) := ⟨blank 1⟩
instance : Mul (Symbol c) := ⟨fun x y => ⟨_,Palette.tensor x.pal y.pal⟩⟩

lemma mk_eq (h : X = Y) {x : Palette X} {y : Palette Y}
    (k : ∀ v a, Tile.perm (Shape.castSlot h a) (x.layer v a) = y.layer v a) :
    mk X x = mk Y y := by
  subst Y
  congr 1
  exact Palette.ext_layer fun v a => (Tile.perm_refl _).symm.trans (k v a)

instance : Monoid (Symbol c) where
  one_mul x := mk_eq (one_mul x.shape) fun v =>
    (Palette.made 0 x.pal v).left_unit
  mul_one x := mk_eq (mul_one x.shape) fun v =>
    (Palette.made x.pal 0 v).right_unit
  mul_assoc x y z := mk_eq (mul_assoc x.shape y.shape z.shape) fun v =>
    Tiling.assoc (Palette.made x.pal y.pal v) (Palette.made y.pal z.pal v)
      (Palette.made _ z.pal v) (Palette.made x.pal _ v)

lemma blank_mul (X Y : Shape c) : blank X * blank Y = blank (X * Y) :=
  congrArg _ Palette.tensor_zero

lemma pal_mul (x y : Symbol c) :
    (x * y).pal = Palette.tensor x.pal y.pal := rfl

end Symbol
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingSymbol

/- C03.Casting.Tally -/
noncomputable section FromC03CastingTally

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
open Function
variable {α β : Type*}

structure Tally (w f : α → ℝ) (x : ℝ) : Prop where
  fin : (support f).Finite
  eq : x = ∑ᶠ i, w i * f i

namespace Tally

variable {w f g : α → ℝ} {x y : ℝ}

lemma finite (h : Tally w f x) : (support fun i => w i * f i).Finite :=
  h.fin.subset (support_mul_subset_right ..)

lemma add (h : Tally w f x) (k : Tally w g y) :
    Tally w (fun i => f i + g i) (x+y) where
  fin := (h.fin.union k.fin).subset (support_add ..)
  eq := by
    simp only [mul_add]
    rw [h.eq,k.eq,finsum_add_distrib h.finite k.finite]

lemma sub (h : Tally w f x) (k : Tally w g y) :
    Tally w (fun i => f i - g i) (x-y) where
  fin := (h.fin.union k.fin).subset (support_sub ..)
  eq := by
    simp only [mul_sub]
    rw [h.eq,k.eq,finsum_sub_distrib h.finite k.finite]

lemma zero (w : α → ℝ) : Tally w (fun _ => 0) 0 :=
  ⟨by simp,by simp⟩

lemma scale (h : Tally w f x) (r : ℝ) : Tally w (fun i => r * f i) (r*x) where
  fin := h.fin.subset (support_mul_subset_right (fun _ => r) _)
  eq := by
    rw [h.eq,mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

lemma same (h : Tally w f x) (k : Tally w g y) (p : ∀ i, f i = g i) :
    x = y := by rw [h.eq,k.eq,funext p]

lemma only (h : Tally w f x) (i : α) (k : ∀ j, j ≠ i → f j = 0) :
    x = w i * f i := by
  rw [h.eq,finsum_eq_single _ i]
  exact fun j ne => by rw [k j ne,mul_zero]

lemma mul (h : Tally w f x) {w' g : β → ℝ} (k : Tally w' g y) :
    Tally (fun p : α × β => w p.1 * w' p.2)
      (fun p => f p.1 * g p.2) (x*y) := by
  have fin : (support fun p : α × β => f p.1 * g p.2).Finite :=
    (h.fin.prod k.fin).subset fun _ e =>
      ⟨left_ne_zero_of_mul e,right_ne_zero_of_mul e⟩
  refine ⟨fin,?_⟩
  rw [finsum_curry _ (fin.subset (support_mul_subset_right (fun p => w p.1 * w' p.2) _)),
    h.eq,k.eq,finsum_mul]
  apply finsum_congr
  intro i
  rw [mul_finsum]
  exact finsum_congr fun _ => mul_mul_mul_comm ..

private lemma fibers (g : α → β) (z : α → ℝ) (fin : (support z).Finite) :
    ∑ᶠ i, z i = ∑ᶠ j, ∑ᶠ i : {i // g i = j}, z (i : α) := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := fin.toFinset) (by simp),
    ← finsum_sum_filter g fin.toFinset z]
  apply finsum_congr
  intro j
  rw [← Finset.sum_subtype_eq_sum_filter]
  exact (finsum_eq_sum_of_support_subset _ (fun _ e =>
    Finset.mem_subtype.mpr (fin.mem_toFinset.mpr e))).symm

section graded

variable {f g : c.g.G → ℝ}

lemma le (h : Tally c.g.weight f x) (k : Tally c.g.weight g y) (p : ∀ i, f i ≤ g i) :
    x ≤ y := by
  rw [← sub_nonneg,(k.sub h).eq]
  exact finsum_nonneg fun i => mul_nonneg (c.g.weight_pos i).le (sub_nonneg.mpr (p i))

lemma live (h : Tally c.g.weight f x) (X : Shape c)
    (k : ∀ a, IsEmpty (X.Slot a) → f a = 0) :
    x = ∑ a : X.live, c.g.weight a * f a := by
  rw [← Finset.attach_eq_univ,
    Finset.sum_attach X.live (fun a => c.g.weight a * f a), h.eq]
  apply finsum_eq_sum_of_support_subset
  intro i e
  exact (X.mem_live i).mpr (by_contra fun hi =>
    right_ne_zero_of_mul e (k i (not_nonempty_iff.mp hi)))

lemma of_empty (X : Shape c) (k : ∀ a, IsEmpty (X.Slot a) → f a = 0) :
    Tally c.g.weight f (∑ᶠ a, c.g.weight a * f a) :=
  ⟨X.live.finite_toSet.subset fun a ha =>
    (X.mem_live a).mpr (by_contra fun h => ha (k a (not_nonempty_iff.mp h))), rfl⟩

abbrev double (c : Loom) := (fun p : c.g.G × c.g.G => c.g.weight p.1 * c.g.weight p.2)

lemma expand (h : Tally c.g.weight f x) (X Y : Shape c) (z : c.g.G × c.g.G → ℝ)
    (k : ∀ p, IsEmpty (X.Slot p.1 × Y.Slot p.2) → z p = 0)
    (e : ∀ d, f d = ∑ᶠ p : Fib d, z p) :
    Tally (double c) z x := by
  have fin : (support z).Finite := by
    refine (X.live.finite_toSet.prod Y.live.finite_toSet).subset fun p hp => ?_
    have a : Nonempty (X.Slot p.1 × Y.Slot p.2) := by
      by_contra he
      exact hp (k p (not_nonempty_iff.mp he))
    exact ⟨(X.mem_live _).mpr (a.map Prod.fst),(Y.mem_live _).mpr (a.map Prod.snd)⟩
  refine ⟨fin,?_⟩
  rw [h.eq,fibers (fun p => p.1 * p.2) _ (fin.subset (support_mul_subset_right (double c) _))]
  apply finsum_congr
  intro d
  rw [e d,mul_finsum]
  apply finsum_congr
  rintro ⟨p,rfl⟩
  rw [c.g.weight_mul]

end graded
end Tally
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingTally

/- C03.Casting.Ledger -/
noncomputable section FromC03CastingLedger

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

def Ledger (X : Shape c) :=
  (a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)

namespace Ledger

def mk (x : (a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)) : Ledger X := x

lemma ext {x y : Ledger X} (h : ∀ a, x a = y a) : x = y :=
  congrArg mk (funext h)

def tiles (x : Ledger X) : Tiling c.S.X X := fun a => (x a).tile

lemma tiles_injective : Function.Injective (tiles : Ledger X → _) :=
  fun _ _ h => ext fun a => Chip.tile_injective (congrFun h a)

instance : Lattice (Ledger X) :=
  inferInstanceAs (Lattice ((a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)))
instance : BoundedOrder (Ledger X) :=
  inferInstanceAs (BoundedOrder ((a : c.g.G) → Chip c.S (c.g.R a) (X.Slot a)))

lemma le_iff {x y : Ledger X} : x ≤ y ↔ ∀ a, x a ≤ y a := Iff.rfl

@[simp] lemma bot_apply (a) : (⊥ : Ledger X) a = ⊥ := rfl
@[simp] lemma top_apply (a) : (⊤ : Ledger X) a = ⊤ := rfl
@[simp] lemma inf_apply (x y : Ledger X) (a) : (x ⊓ y) a = x a ⊓ y a := rfl
@[simp] lemma sup_apply (x y : Ledger X) (a) : (x ⊔ y) a = x a ⊔ y a := rfl

instance : Len (Ledger X) := ⟨fun x => ∑ᶠ a, c.g.weight a * (x a).mass⟩

lemma tally_len (x : Ledger X) :
    Tally c.g.weight (fun a => (x a).mass) (len x) :=
  Tally.of_empty X (fun _ _ => Chip.mass_empty _)

instance : ValLat (Ledger X) where
  len_mono x y h := (tally_len x).le (tally_len y) fun a => Chip.mass_mono (h a)
  len_val x y := ((tally_len _).add (tally_len _)).same
    ((tally_len x).add (tally_len y)) fun _ => Chip.mass_val ..

lemma len_bot : len (⊥ : Ledger X) = 0 :=
  (tally_len _).same (.zero _) (fun _ => Chip.mass_bot)

def rk (X : Shape c) : ℝ := len (⊤ : Ledger X)

lemma tally_rk (X : Shape c) :
    Tally c.g.weight (fun a => (Fintype.card (X.Slot a) : ℝ)) (rk X) := by
  simpa [rk] using (tally_len (⊤ : Ledger X))

lemma rk_dot (a : c.g.G) : rk (Shape.dot a) = c.g.weight a := by
  rw [(tally_rk _).only a]
  · have : Unique ((Shape.dot a).Slot a) :=
      ⟨⟨Shape.spot a⟩,fun i => (Shape.spot_eq i).symm⟩
    simp
  · intro j h
    have : IsEmpty ((Shape.dot a).Slot j) := ⟨fun i => h (Shape.slot_dot i)⟩
    simp

def Clean (x : Ledger X) := ∀ a, (x a).Clean
def Reg (x : Ledger X) := ∀ a, (x a).Reg

def deg (p : Palette X) (x : Ledger X) : ℝ :=
  ∑ᶠ a, c.g.weight a * Chip.deg (p a) (x a)

def D (p : Palette X) : Deg (Ledger X) ℝ := ⟨Reg,deg p⟩

lemma tally_deg (p : Palette X) (x : Ledger X) :
    Tally c.g.weight (fun a => Chip.deg (p a) (x a)) (deg p x) :=
  Tally.of_empty X (fun _ _ => Chip.deg_empty ..)

lemma clean_top : Clean (⊤ : Ledger X) := fun _ => Chip.clean_top

lemma Clean.reg {x : Ledger X} (h : x.Clean) : x.Reg :=
  fun a => (h a).reg

lemma Clean.deg {x : Ledger X} (h : x.Clean) : deg 0 x = 0 :=
  (tally_deg 0 x).same (.zero _) (fun a => (h a).deg)

lemma reg_top : Reg (⊤ : Ledger X) := clean_top.reg

lemma deg_nonpos (x : Ledger X) : deg 0 x ≤ 0 :=
  (tally_deg 0 x).le (.zero _) (fun _ => Chip.deg_nonpos _)

lemma deg_mono {p q : Palette X} (h : p ≤ q) (x : Ledger X) :
    deg p x ≤ deg q x :=
  (tally_deg p x).le (tally_deg q x) (fun a => Chip.deg_mono (h a) _)

lemma deg_indep (d a b o : Palette X)
    (h : ∀ v, d.layer v = a.layer v ∧ o.layer v = b.layer v ∨
      d.layer v = b.layer v ∧ o.layer v = a.layer v)
    (x : Ledger X) :
    deg d x + deg o x = deg a x + deg b x := by
  apply ((tally_deg d x).add (tally_deg o x)).same
    ((tally_deg a x).add (tally_deg b x))
  intro i
  refine Chip.deg_indep _ _ _ _ (fun v => ?_) _
  rcases h v with e|e
  · exact .inl ⟨congrFun e.1 i,congrFun e.2 i⟩
  · exact .inr ⟨congrFun e.1 i,congrFun e.2 i⟩

lemma deg_inc_le {p q : Palette X} {t : c.P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (h : ∀ v a, q.layer v a ≤ (p.layer v a).slide (t v))
    {x y : Ledger X} (k : x ≤ y) :
    deg q y - deg p y - (deg q x - deg p x) ≤ (∑ᶠ v, c.ν v * t v) * (len y - len x) :=
  (((tally_deg q y).sub (tally_deg p y)).sub ((tally_deg q x).sub (tally_deg p x))).le
    (((tally_len y).sub (tally_len x)).scale _)
    fun a => Chip.deg_inc_le ht (fun v => h v a) (k a)

end Ledger
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingLedger

/- C02.Window.Cylinder -/
noncomputable section FromC02WindowCylinder

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil AR G Wire

variable {F : Frame} [Copies F] {A B C : F} (z : (Frame.Gate _ (Frame.box _ A B) C))
  {W : Web F} [Lat W] {d : Band} {I J K : Slots}

namespace Row

def tube (x : SlotPane W A d I) : SlotPane W C d I :=
  ⟨side z x.val 0, by
    have h : InCap 0 0 (0 : W B) := by simp [InCap]
    simpa [side] using (x.cap.gten h).gact (sideGate z I)⟩

@[simp] lemma tube_val (x : SlotPane W A d I) :
    (tube z x).val = side z x.val 0 := rfl

lemma tube_bot : tube z (⊥ : SlotPane W A d I) = ⊥ := by
  apply Pane.ext
  simp [side, anchor, Lat.shift_ten, Lat.act_shift]

lemma tube_top : tube z (⊤ : SlotPane W A d I) = ⊤ := by
  apply Pane.ext
  simp [side, anchor, Lat.shift_ten, Lat.act_shift]

lemma tube_inf (x y : SlotPane W A d I) :
    tube z (x ⊓ y) = tube z x ⊓ tube z y := by
  apply Pane.ext
  simp only [tube_val, Pane.val_inf, side, Lat.inf_ten, Lat.act_inf]

lemma tube_sup (x y : SlotPane W A d I) :
    tube z (x ⊔ y) = tube z x ⊔ tube z y := by
  apply Pane.ext
  simp only [tube_val, Pane.val_sup, side, Lat.sup_ten, Lat.act_sup]

omit [Lat W] in
lemma side_gate (x : Row W A I) (f : (Frame.Gate _ (Frame.box _ (F.copy I) A) (Frame.box _ (F.copy J) A)))
    (g : (Frame.Gate _ (Frame.box _ (F.copy I) C) (Frame.box _ (F.copy J) C))) (b : (Frame.Gate _ B B))
    (h : (Frame.seq _ (Frame.par _ f b) (sideGate z J)) = (Frame.seq _ (sideGate z I) g)) :
    side z ((Web.act _ f x)) 0 = (Web.act _ g (side z x 0)) := by
  simpa [side] using congrArg (fun k => (Web.act _ k (((Web.ten _ x (W.o B)))))) h

lemma tube_ctrl (g : I → ((Frame.Gate _ A A))) (b : (Frame.Gate _ B B)) (x : SlotPane W A d I) :
    tube z (Pane.ctrl I g x) = Pane.ctrl I (fun i => parallel z (g i) b) (tube z x) :=
  Pane.ext (side_gate z _ _ _ b
    (F.faithful (by simp [Frame.forall_pack, forall_write, parallel])))

variable [Blocks W]

lemma tube_perm (e : I ≃ J) (x : SlotPane W A d I) :
    tube z ((bandCell W A d).perm I J e x) =
      (bandCell W C d).perm I J e (tube z x) :=
  Pane.ext (side_gate z _ _ _ (F.id B)
    (F.faithful (by simp [Frame.forall_pack, forall_write])))

lemma tube_stack (x : K → SlotPane W A d I) :
    tube z ((bandCell W A d).stack K I x) =
      (bandCell W C d).stack K I (fun k => tube z (x k)) := by
  apply Pane.ext
  simp only [bandCell, tube_val, side, Pane.val_act, Pane.val_stack]
  have h := W.act_par (F.rowsFuse A K I) (F.id B) (stack K (fun k => (x k).val)) 0
  rw [Web.act_id] at h
  rw [← h, stack_constant_ctrl, ← Blocks.stack_ten]
  simp only [← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω k i a b; rw [eval_sideGate]

lemma tube_pad (k : K) (x : SlotPane W A d I) :
    tube z ((bandCell W A d).pad K I k x) =
      (bandCell W C d).pad K I k (tube z x) := by
  rw [Cell.pad, tube_stack, Cell.pad]
  congr 1
  funext j
  simp only [Slots.only, apply_ite (tube z), tube_bot]

lemma tube_mix (g : I.GLQ) (x : SlotPane W A d I) :
    tube z ((bandCell W A d).mix I g x) =
      (bandCell W C d).mix I g (tube z x) := by
  apply Pane.ext
  change side z (mix I g x.val) 0 = mix I g (side z x.val 0)
  rw [side, side, sideGate, Web.act_seq, Web.act_seq, Blocks.mix_act, Blocks.mix_ten]

lemma tube_sync :
    Cell.Sync (bandCell W A d) (bandCell W C d) (fun _ x y => tube z x = y) where
  bot _ := tube_bot z
  top _ := tube_top z
  inf := by rintro _ _ _ _ _ rfl rfl; apply tube_inf
  sup := by rintro _ _ _ _ _ rfl rfl; apply tube_sup
  stack K I x _ e := by rw [tube_stack, funext e]
  perm := by rintro _ _ _ _ _ rfl; apply tube_perm
  mix := by rintro _ _ _ _ rfl; apply tube_mix
  reflect K I k x y h := by
    rw [tube_pad] at h
    have q := congrArg Pane.val h
    rw [val_band_pad, val_band_pad] at q
    have t := (stack_eq_iff ..).mp
      ((Web.ord (W := W) (F.rowsFuse C K I)).injective q) k
    exact Pane.ext (by simpa [Slots.only] using t)

lemma tube_push [Cell.ExactTheory] (m : Glass W A d) (n : Glass W C d)
    (f : Wire A I J) :
    ∀ x, tube z (m.push f x) = n.push (f.map (left z)) (tube z x) := by
  refine induction_slots
    (fun f => ∀ x, tube z (m.push f x) = n.push (f.map (left z)) (tube z x)) ?_ ?_ ?_ f
  · intro _ _ _ x
    rw [map_rat, n.push_rat, m.push_rat]
    exact (Cell.ExactTheory.sync m n (tube_sync z)).map _ rfl
  · intro _ g x
    rw [map_beads g (fun i => parallel z (g i) (F.id B)) (left z) (fun i => left_bead z _),
      n.push_beads, m.push_beads, tube_ctrl z g (F.id B)]
  · intro _ _ _ _ _ h k x
    rw [Matrix.map_mul, n.push_mul, m.push_mul, h, k]

def cyl (x : SlotPane W A d I) (J : Slots) : SlotPane W C d (I.prod J) :=
  layPane (Equiv.prodComm ..) (fun _ : J => tube z x)

lemma cyl_val (x : SlotPane W A d I) (J : Slots) :
    (cyl z x J).val = tensor z x.val 0 := by
  rw [cyl, val_layPane, tensor_zero_right]
  rfl

lemma mem_cyl (n : Glass W C d) (x : SlotPane W A d I) (J : Slots)
    (v : I.prod J → n.V) :
    v ∈ n.read (cyl z x J) ↔ ∀ j, (fun i => v (i,j)) ∈ n.read (tube z x) :=
  mem_layPane ..

variable (m : Glass W A d) (n : Glass W C d)

lemma play_tensor_left (f : Wire A I K) (J : Slots) [DecidableEq J]
    (v : I × J → n.V) (k j) :
    n.play (Wire.tensor z f (1 : Wire B J J)) v (k,j) =
      n.play (f.map (left z)) (fun i => v (i,j)) k := by
  rw [n.play_apply, Fintype.sum_prod_type, n.play_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [tensor_apply]
  · intro a _ h
    simp [tensor_apply, Ne.symm h]
  · simp

lemma cyl_push [Cell.ExactTheory] (f : Wire A I K) (x) (J : Slots) [DecidableEq J] :
    cyl z (m.push f x) J = n.push (Wire.tensor z f (1 : Wire B J J)) (cyl z x J) := by
  apply n.injective
  ext w
  rw [n.read_push, Submodule.mem_map, mem_cyl, tube_push z m n, n.read_push]
  simp only [Submodule.mem_map]
  constructor
  · intro h
    choose v hv ev using h
    refine ⟨fun p => v p.2 p.1, (mem_cyl ..).mpr hv, ?_⟩
    funext ⟨k,j⟩
    rw [play_tensor_left]
    exact congrFun (ev j) k
  · rintro ⟨v,hv,rfl⟩ j
    refine ⟨_, (mem_cyl ..).mp hv j, ?_⟩
    exact funext fun k => (play_tensor_left ..).symm

lemma tube_passive (x : SlotPane W A d I) (v : I → n.V) (hv : v ∈ n.read (tube z x))
    (b : Entry B) :
    (fun i => n.rep (right z b) (v i)) ∈ n.read (tube z x) := by
  induction b using Wire.induction with
  | gate g =>
    rw [right_bead, n.rep_bead]
    have h := n.operate_mem (fun _ => parallel z (F.id A) g) (tube z x) v hv
    rwa [← tube_ctrl z (fun _ => F.id A) g, Pane.ctrl_id] at h
  | add _ _ h k =>
    rw [map_add, map_add]
    exact (n.read (tube z x)).add_mem h k
  | smul q _ h =>
    rw [map_smul, map_smul]
    exact (n.read (tube z x)).smul_mem q h

lemma play_tensor_right (I : Slots) [DecidableEq I] (g : Wire B J K)
    (v : I × J → n.V) (k) :
    (fun i => n.play (Wire.tensor z (1 : Wire A I I) g) v (i,k)) =
      ∑ j, fun i => n.rep (right z (g k j)) (v (i,j)) := by
  funext i
  rw [n.play_apply, Fintype.sum_prod_type, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [tensor_apply]
  · intro a _ h
    simp [tensor_apply, Ne.symm h]
  · simp

lemma cyl_passive [DecidableEq I] (x : SlotPane W A d I) (g : Wire B J K) :
    n.push (Wire.tensor z (1 : Wire A I I) g) (cyl z x J) ≤ cyl z x K := by
  rw [← n.read_le, n.read_push]
  rintro w ⟨v,hv,rfl⟩
  change v ∈ n.read (cyl z x J) at hv
  rw [mem_cyl] at hv ⊢
  intro k
  rw [play_tensor_right]
  exact Submodule.sum_mem _ (fun j _ => tube_passive z n x _ (hv j) _)

end Row
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowCylinder

/- C03.Casting.ChipTensor -/
noncomputable section FromC03CastingChipTensor

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting.Chip
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

variable (z : (Frame.Gate _ (Frame.box _ A B) C))

def right (κ : Type) [Fintype κ] (x : Chip S A ι) : Chip S C (ι × κ) where
  tile := Tile.tensor z x.tile 0
  ind h := (ind_invariant S.X).act
    (Row.zip z (tray _ (h.map Prod.fst)) (tray _ (h.map Prod.snd)))
    (Screen.ind_l (x.ind (h.map Prod.fst)))

def left (ι : Type) [Fintype ι] (y : Chip S B κ) : Chip S C (ι × κ) where
  tile := Tile.tensor z 0 y.tile
  ind h := (ind_invariant S.X).act
    (Row.zip z (tray _ (h.map Prod.fst)) (tray _ (h.map Prod.snd)))
    (Screen.ind_r (y.ind (h.map Prod.snd)))

lemma tile_right (x : Chip S A ι) :
    (right z κ x).tile = Tile.tensor z x.tile 0 := rfl

lemma tile_left (y : Chip S B κ) :
    (left z ι y).tile = Tile.tensor z 0 y.tile := rfl

lemma right_bot : right z κ (⊥ : Chip S A ι) = ⊥ := by
  apply tile_injective
  rw [tile_right,tile_bot,tile_bot,Tile.tensor_zero]

lemma right_top : right z κ (⊤ : Chip S A ι) = ⊤ := by
  apply tile_injective
  rw [tile_right,tile_top,tile_top,← Tile.flat_zero,Tile.tensor_flat,add_zero]

lemma right_sup (x y : Chip S A ι) :
    right z κ (x ⊔ y) = right z κ x ⊔ right z κ y := by
  apply Chip.ext
  apply Tile.ext
  funext
  simp [tile_right,Tile.row_tensor,Row.tensor,Lat.sup_ten,Lat.act_sup]

lemma mass_right (x : Chip S A ι) :
    (right z κ x).mass = x.mass * Fintype.card κ := by
  rcases isEmpty_or_nonempty ι with i|i
  · simp [mass_empty]
  rcases isEmpty_or_nonempty κ with k|k
  · simp [mass_empty]
  rw [mass_eq _ (inferInstanceAs (Nonempty (ι × κ))),mass_eq x i,tile_right,Tile.row_tensor,Row.tensor,
    len_act,len_ten,Tile.row_zero,len_zero_eq,Fintype.card_prod,Nat.cast_mul]
  ring

lemma Reg.right {x : Chip S A ι} (hx : x.Reg) : (right z κ x).Reg := by
  intro h
  rw [tile_right,Tile.row_tensor,Row.tensor,S.h_act,S.h_ten,Tile.row_zero,
    show S.h (0 : Row S.X B (tray _ (h.map Prod.snd))) = 0 from S.h_zero,add_zero]
  exact hx _

lemma Reg.left {y : Chip S B κ} (hy : y.Reg) : (left z ι y).Reg := by
  intro h
  rw [tile_left,Tile.row_tensor,Row.tensor,S.h_act,S.h_ten,Tile.row_zero,
    show S.h (0 : Row S.X A (tray _ (h.map Prod.fst))) = 0 from S.h_zero,zero_add]
  exact hy _

lemma Reg.inf {x y : Chip S A ι} (hx : x.Reg) (hy : y.Reg) : (x ⊓ y).Reg :=
  fun h => (S.h_inf_sup_finite (hx h) (hy h)).1

lemma Reg.sup {x y : Chip S A ι} (hx : x.Reg) (hy : y.Reg) : (x ⊔ y).Reg :=
  fun h => (S.h_inf_sup_finite (hx h) (hy h)).2

lemma mass_grid (x : Chip S A ι) (y : Chip S B κ) :
    (right z κ x ⊓ left z ι y).mass = x.mass * y.mass := by
  rcases isEmpty_or_nonempty ι with i|i
  · simp [mass_empty]
  rcases isEmpty_or_nonempty κ with k|k
  · simp [mass_empty]
  rw [mass_eq _ (inferInstanceAs (Nonempty (ι × κ))),mass_eq x i,mass_eq y k,Fintype.card_prod,Nat.cast_mul]
  simp only [tile_inf,tile_right,tile_left,Tile.row_inf,Tile.row_tensor,Tile.row_zero,
    Row.tensor,← Lat.act_inf,len_act]
  rw [mul_mul_mul_comm _ (len (x.tile.row i))]
  exact congrArg _ (Screen.len_rect (x.ind i) (y.ind k))

lemma ref_tensor (a : Dye S A ι) (b : Dye S B κ) (h) :
    (Dye.tensor z a b).ref h = fun v =>
      (Web.act _ (Row.zip z (tray _ (h.map Prod.fst)) (tray _ (h.map Prod.snd)))
        (((Web.ten _ (a.ref (h.map Prod.fst) v) (b.ref (h.map Prod.snd) v))))) := rfl

lemma deg_grid [Stage.GridTheory] (hr : Robust S)
    (a : Dye S A ι) (b : Dye S B κ) {x y} (hx : Reg x) (hy : Reg y) :
    let d := deg (Dye.tensor z a b)
    let X := right z κ x
    let Y := left z ι y
    d (X ⊓ Y) = deg a x * y.mass + x.mass * deg b y ∧
    d (X ⊔ Y) = d X + d Y - d (X ⊓ Y) := by
  dsimp only
  rcases isEmpty_or_nonempty ι with i|i
  · simp [deg_empty,mass_empty]
  rcases isEmpty_or_nonempty κ with k|k
  · simp [deg_empty,mass_empty]
  obtain ⟨u,v⟩ := S.val_grid hr (a.valid i) (b.valid k) (x.ind i) (y.ind k) (hx i) (hy k)
  have p : Nonempty (ι × κ) := inferInstance
  simp only [fun t => deg_eq (Dye.tensor z a b) t p, deg_eq a x i, deg_eq b y k,
    mass_eq x i,mass_eq y k,Fintype.card_prod,Nat.cast_mul,
    tile_inf,tile_sup,tile_right,tile_left,Tile.row_inf,Tile.row_sup,Tile.row_tensor,
    Tile.row_zero,Row.tensor,← Lat.act_inf,← Lat.act_sup,ref_tensor,S.val_act]
  constructor
  · rw [u]; ring
  · rw [v,mul_sub,mul_add]

lemma pane_right (x : Chip S A ι) (h : Nonempty (ι × κ)) :
    (right z κ x).pane h =
      Row.cyl z (x.pane (h.map Prod.fst)) (tray _ (h.map Prod.snd)) :=
  Pane.ext (Row.cyl_val z (x.pane (h.map Prod.fst)) (tray _ (h.map Prod.snd))).symm

variable [Polished S.X]

lemma Part.right {e : ι → τ} {x : Chip S A ι} {y}
    (p : Part e x y) (f : κ → υ) (hf : Function.Injective f) :
    Part (Prod.map e f) (right z κ x) (right z υ y) :=
  Tile.Part.tensor z p (Tile.part_zero _ hf)

variable [Cell.ExactTheory]

lemma right_map [DecidableEq κ] (m : Wire A ι τ) (x : Chip S A ι) :
    right z κ (map m x) =
      map (Wire.tensor z m (1 : Wire B κ κ)) (right z κ x) := by
  rcases isEmpty_or_nonempty (τ × κ) with k|k
  · exact Subsingleton.elim ..
  rcases isEmpty_or_nonempty ι with i|i
  · rw [Subsingleton.elim x ⊥,(gc _).l_bot,right_bot,right_bot,(gc _).l_bot]
  have j := k.map Prod.snd
  have a := k.map Prod.fst
  have b : Nonempty (ι × κ) := inferInstance
  apply pane_injective k
  dsimp only
  rw [pane_map _ _ b k, pane_right, pane_right, pane_map _ _ i a]
  exact Row.cyl_push z (I := tray _ i) (K := tray _ a) (model S A) (model S C)
    m (x.pane i) (tray _ j)

lemma passive [DecidableEq ι] (x : Chip S A ι) (n : Wire B κ τ) :
    map (Wire.tensor z (1 : Wire A ι ι) n) (right z κ x) ≤ right z τ x := by
  rcases isEmpty_or_nonempty (ι × κ) with j|j
  · rw [Subsingleton.elim (right z κ x) ⊥,(gc _).l_bot]
    exact bot_le
  intro k
  have i := j.map Prod.fst
  change (map (Wire.tensor z (1 : Wire A ι ι) n) (right z κ x)).pane k ≤ (right z τ x).pane k
  rw [pane_map _ _ j k, pane_right, pane_right]
  exact Row.cyl_passive z (I := tray _ i) (J := tray _ (j.map Prod.snd)) (K := tray _ (k.map Prod.snd))
    (model S C) (x.pane i) n

lemma swap (z' : (Frame.Gate _ (Frame.box _ B A) C)) (x : Chip S A ι) :
    map (Wire.line (Equiv.prodComm ..) (fun _ => (Frame.seq _ (Frame.inv _ z) (Frame.seq _ (S.F.swap _ _) z'))))
      (right z κ x) = left z' κ x := by
  apply tile_injective
  rw [tile_line,tile_right,tile_left]
  exact Tile.tensor_swap ..

end Conjectures.Bsd.BookModel.C03.Casting.Chip

end
end
end FromC03CastingChipTensor

/- C03.Casting.LedgerTensor -/
noncomputable section FromC03CastingLedgerTensor

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ledger

abbrev Bin (X Y : Shape c) :=
  ∀ a b d : c.g.G, a*b=d → Chip c.S (c.g.R d) (X.Slot a × Y.Slot b)

def Packed (f : Bin X Y) (x : Ledger (X*Y)) :=
  ∀ ⦃a b d⦄ (h : a*b=d), Chip.Part (X.cat Y h) (f a b d h) (x d)

namespace Packed
variable {f g : Bin X Y} {x y : Ledger (X*Y)}

lemma unique (p : Packed f x) (q : Packed f y) : x = y := by
  apply Ledger.ext
  intro d
  apply Chip.test_eq
  intro k
  obtain ⟨a,b,h,i,j,rfl⟩ := X.cat_cover Y k
  exact ⟨_,_,_,f a b d h,⟨(i,j),rfl⟩,p h,q h⟩

lemma le (p : Packed f x) (q : Packed g y) (l : ∀ a b d h, f a b d h ≤ g a b d h) :
    x ≤ y := by
  intro d
  apply Chip.test
  intro k
  obtain ⟨a,b,h,i,j,rfl⟩ := X.cat_cover Y k
  exact ⟨_,_,_,_,_,⟨(i,j),rfl⟩,p h,q h,l a b d h⟩

lemma same (p : Packed f x) (q : Packed g y) (e : ∀ a b d h, f a b d h = g a b d h) :
    x = y := by
  obtain rfl : f = g := by funext a b d h; exact e a b d h
  exact p.unique q

lemma top : Packed (X := X) (Y := Y) (fun _ _ _ _ => ⊤) ⊤ :=
  fun _ _ _ h => Tile.part_flat _ (X.cat_inj Y h) _

lemma inf (p : Packed f x) (q : Packed g y) :
    Packed (fun a b d h => f a b d h ⊓ g a b d h) (x ⊓ y) :=
  fun _ _ _ h => Chip.Part.inf (p h) (q h)

lemma sup (p : Packed f x) (q : Packed g y) :
    Packed (fun a b d h => f a b d h ⊔ g a b d h) (x ⊔ y) :=
  fun _ _ _ h => Chip.Part.sup (p h) (q h)

lemma reg (p : Packed f x) (k : ∀ a b d h, (f a b d h).Reg) : x.Reg :=
  fun d => (Chip.reg_pack (X.divides Y d) (fun i => f _ _ _ i.2) _ (fun i => p i.2)).mpr
    (fun i => k _ _ _ i.2)

lemma tally_len (p : Packed f x) :
    Tally (Tally.double c) (fun i => (f i.1 i.2 _ rfl).mass) (len x) := by
  refine (Ledger.tally_len x).expand X Y _ (fun _ _ => Chip.mass_empty _) ?_
  intro d
  rw [Chip.mass_pack (X.divides Y d) (fun i => f _ _ _ i.2) _ (fun i => p i.2)]
  exact finsum_congr (by rintro ⟨i,rfl⟩; rfl)

lemma tally_deg (p : Packed f x) (rx : x.Reg) (u : Palette X) (v : Palette Y) :
    Tally (Tally.double c)
      (fun i => Chip.deg (Dye.tensor (c.g.zip rfl) (u i.1) (v i.2)) (f i.1 i.2 _ rfl))
      (deg (Palette.tensor u v) x) := by
  refine (Ledger.tally_deg _ x).expand X Y _ (fun _ _ => Chip.deg_empty ..) ?_
  intro d
  rw [Chip.deg_pack (X.divides Y d) (fun i => f _ _ _ i.2) _ (fun i => p i.2)
    (fun i => Dye.tensor (c.g.zip i.2) (u i.1.1) (v i.1.2)) _
    (fun i => Palette.part u v i.2) (rx d)]
  exact finsum_congr (by rintro ⟨i,rfl⟩; rfl)

end Packed

variable [Cell.ExactTheory]

def assemble (f : Bin X Y) : Ledger (X*Y) :=
  mk fun d => Chip.pack (X.divides Y d) (fun p => f _ _ _ p.2)

lemma packed (f : Bin X Y) : Packed f (assemble f) :=
  fun a b d h => Chip.part_pack (X.divides Y d) (fun p => f _ _ _ p.2) ⟨(a,b),h⟩

def right (x : Ledger X) (Y : Shape c) : Ledger (X*Y) :=
  assemble fun a b _ h => Chip.right (c.g.zip h) (Y.Slot b) (x a)

def left (X : Shape c) (y : Ledger Y) : Ledger (X*Y) :=
  assemble fun a b _ h => Chip.left (c.g.zip h) (X.Slot a) (y b)

lemma packed_right (x : Ledger X) (Y : Shape c) :
    Packed (fun a b _ h => Chip.right (c.g.zip h) (Y.Slot b) (x a)) (right x Y) :=
  packed _

lemma packed_left (X : Shape c) (y : Ledger Y) :
    Packed (fun a b _ h => Chip.left (c.g.zip h) (X.Slot a) (y b)) (left X y) :=
  packed _

lemma made_right (x : Ledger X) (Y : Shape c) :
    Tiling.Made x.tiles (0 : Tiling c.S.X Y) (right x Y).tiles :=
  fun _ _ _ h => packed_right x Y h

lemma len_right (x : Ledger X) (Y : Shape c) :
    len (right x Y) = len x * rk Y :=
  (packed_right x Y).tally_len.same ((tally_len x).mul (tally_rk Y))
    (fun _ => Chip.mass_right ..)

lemma right_top (X Y : Shape c) : right (⊤ : Ledger X) Y = ⊤ :=
  (packed_right _ Y).same Packed.top (fun _ _ _ _ => Chip.right_top _)

lemma right_sup (x y : Ledger X) (Y : Shape c) :
    right (x ⊔ y) Y = right x Y ⊔ right y Y :=
  (packed_right _ Y).same ((packed_right x Y).sup (packed_right y Y))
    (fun _ _ _ _ => Chip.right_sup ..)

lemma len_grid (x : Ledger X) (y : Ledger Y) :
    len (right x Y ⊓ left X y) = len x * len y :=
  ((packed_right x Y).inf (packed_left X y)).tally_len.same
    ((tally_len x).mul (tally_len y)) (fun _ => Chip.mass_grid ..)

theorem grid [Stage.GridTheory] (u : Palette X) (v : Palette Y)
    {x : Ledger X} {y : Ledger Y} (hx : x.Reg) (hy : y.Reg) :
    let d := deg (Palette.tensor u v)
    let s := right x Y
    let t := left X y
    (s ⊓ t).Reg ∧
    d (s ⊓ t) = deg u x * len y + len x * deg v y ∧
    d (s ⊔ t) = d s + d t - d (s ⊓ t) := by
  have p := packed_right x Y
  have q := packed_left X y
  have hp := p.reg fun _ _ _ _ => (hx _).right _
  have hq := q.reg fun _ _ _ _ => (hy _).left _
  have hi : (right x Y ⊓ left X y).Reg := fun _ => (hp _).inf (hq _)
  have hs : (right x Y ⊔ left X y).Reg := fun _ => (hp _).sup (hq _)
  have ti := (p.inf q).tally_deg hi u v
  have g (a b) := Chip.deg_grid (c.g.zip rfl) c.robust (u a) (v b) (hx a) (hy b)
  exact ⟨hi,
    ti.same (((tally_deg u x).mul (tally_len y)).add ((tally_len x).mul (tally_deg v y)))
      (fun i => (g i.1 i.2).1),
    ((p.sup q).tally_deg hs u v).same
      (((p.tally_deg hp u v).add (q.tally_deg hq u v)).sub ti)
      (fun i => (g i.1 i.2).2)⟩

end Ledger
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingLedgerTensor

/- C03.Casting.Braid -/
noncomputable section FromC03CastingBraid

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
open Grading Wire

lemma Shape.revDiv (X Y : Shape c) (d) :
    Divides (fun p : Fib d => Y.cat X (rev p.2)) where
  inj p := Y.cat_inj X _
  eq {p q} _ _ e := (Fib.flip d).injective
    ((Y.divides X d).eq (p := Fib.flip d p) (q := Fib.flip d q) e)
  cover i := by
    obtain ⟨p,k,rfl⟩ := (Y.divides X d).cover i
    exact ⟨Fib.flip d p,k,rfl⟩

namespace Ribbon

def crossing (X Y : Shape c) (p : a*b=d) :
    Wire (c.g.R d) (X.Slot a × Y.Slot b) (Y.Slot b × X.Slot a) :=
  line (Equiv.prodComm ..) (fun _ => c.g.twist p)

def braid (X Y : Shape c) : Ribbon (X*Y) (Y*X) :=
  mk fun d => (exists_sections (X.divides Y d) (X.revDiv Y d)
    (fun p => crossing X Y p.2)).choose

lemma braid_sec (X Y : Shape c) (p : a*b=d) :
    Section (X.cat Y p) (Y.cat X (rev p)) (crossing X Y p) (braid X Y d) :=
  (exists_sections (X.divides Y d) (X.revDiv Y d)
    (fun p => crossing X Y p.2)).choose_spec ⟨(a,b),p⟩

lemma braid_sends (X Y : Shape c) (p : a*b=d) (i j) :
    Sends (braid X Y d) (X.cat Y p (i,j)) (Y.cat X (rev p) (j,i))
      (bead (c.g.twist p)) :=
  (braid_sec X Y p).sends (Sends.line _ _ (i,j))

lemma braid_braid (X Y : Shape c) : comp (braid Y X) (braid X Y) = unit (X*Y) := by
  apply ext
  intro d
  ext j k : 1
  obtain ⟨a,b,p,i,t,rfl⟩ := X.cat_cover Y k
  have := (braid_sends Y X (rev p) t i).mul (braid_sends X Y p i t)
  rw [← bead_seq,c.g.twist_twist,bead_id] at this
  exact this.same (Sends.one _) j

lemma braid_nat {X' Y' : Shape c} (u : Ribbon X X') (v : Ribbon Y Y') :
    comp (braid X' Y') (tensor u v) = comp (tensor v u) (braid X Y) := by
  apply ext
  intro d
  ext j k : 1
  obtain ⟨a,b,p,i,t,rfl⟩ := X.cat_cover Y k
  have lhs := (braid_sec X' Y' p).mul (sec u v p)
  have rhs := (sec v u (rev p)).mul (braid_sec X Y p)
  have e : crossing X' Y' p * Wire.tensor (c.g.zip p) (u a) (v b) =
      Wire.tensor (c.g.zip (rev p)) (v b) (u a) * crossing X Y p := by
    ext ⟨s,r⟩ h : 1
    rw [crossing,crossing,mul_line,
      show (s,r) = Equiv.prodComm _ _ (r,s) from rfl,
      line_mul _ (Equiv.prodComm ..).injective _ _ (r,s)]
    exact c.g.pair_twist p _ _
  rw [e] at lhs
  exact lhs.test rhs (i,t) j

lemma unit_sends (X : Shape c) (a) (i) :
    Sends (unit X a) i i (bead (c.S.F.id (c.g.R a))) := by
  rw [bead_id]; exact Sends.one i

lemma cast_sends (h : X = Y) (a) (i : X.Slot a) (j : Y.Slot a) (e : i.val = j.val) :
    Sends (cast h a) i j 1 := by
  subst Y
  cases Shape.Slot.ext e
  rw [cast_rfl]
  exact Sends.one i

lemma hex (X Y Z : Shape c) :
    braid (X*Y) Z =
      comp (cast (mul_assoc Z X Y))
        (comp (tensor (braid X Z) (unit Y))
          (comp (cast (mul_assoc X Z Y).symm)
            (comp (tensor (unit X) (braid Y Z))
              (cast (mul_assoc X Y Z))))) := by
  apply ext
  intro f
  ext h k : 1
  obtain ⟨d,e,q,v,k,rfl⟩ := (X*Y).cat_cover Z k
  obtain ⟨a,b,p,i,j,rfl⟩ := X.cat_cover Y v
  have r : b*e=b*e := rfl
  have s : a*(b*e)=f := by rw [← mul_assoc,p,q]
  have u : a*e=a*e := rfl
  have t : (a*e)*b=f := by rw [mul_assoc,mul_comm e b,s]
  have h₁ := cast_sends (mul_assoc X Y Z) f
    ((X*Y).cat Z q (X.cat Y p (i,j),k)) (X.cat (Y*Z) s (i,Y.cat Z r (j,k))) (by simp)
  have h₂ := tensor_sends s (unit_sends X a i) (braid_sends Y Z r j k)
  have h₃ := cast_sends (mul_assoc X Z Y).symm f
    (X.cat (Z*Y) s (i,Z.cat Y (rev r) (k,j))) ((X*Z).cat Y t (X.cat Z u (i,k),j)) (by simp)
  have h₄ := tensor_sends t (braid_sends X Z u i k) (unit_sends Y b j)
  have h₅ := cast_sends (mul_assoc Z X Y) f
    ((Z*X).cat Y t (Z.cat X (rev u) (k,i),j))
    (Z.cat (X*Y) (rev q) (k,X.cat Y p (i,j))) (by simp)
  have rhs := h₅.mul (h₄.mul (h₃.mul (h₂.mul h₁)))
  rw [pair_bead,pair_bead,mul_one,one_mul,one_mul,← bead_seq,
    ← c.g.hexagon p q r s u t] at rhs
  exact (braid_sends (X*Y) Z q _ k).same rhs h

end Ribbon
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingBraid

/- C03.Casting.Nullity -/
noncomputable section FromC03CastingNullity

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting.Chip
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {P : Type} {ν : P → ℝ} {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]
open Wire

variable [Polished S.X] [Cell.ExactTheory]

lemma comap_mul (g : Wire A κ τ) (f : Wire A ι κ) (z : Chip S A τ) :
    comap (g * f) z = comap f (comap g z) := by
  apply read_injective
  rw [read_comap, read_comap, read_comap, (model S A).play_mul, Submodule.comap_comp]

lemma comap_one [DecidableEq ι] (x : Chip S A ι) :
    comap (1 : Wire A ι ι) x = x := by
  apply read_injective
  rw [read_comap,(model S A).play_one,Submodule.comap_id]

lemma map_inf_comap (f : Wire A ι κ) (x : Chip S A ι) (y : Chip S A κ) :
    map f (x ⊓ comap f y) = map f x ⊓ y := by
  apply read_injective
  rw [read_map,read_inf,read_inf,read_map,read_comap]
  apply le_antisymm
  · rintro _ ⟨v,⟨a,b⟩,rfl⟩
    exact ⟨⟨v,a,rfl⟩,b⟩
  · rintro _ ⟨⟨v,a,rfl⟩,b⟩
    exact ⟨v,⟨a,b⟩,rfl⟩

lemma comap_map_sup (f : Wire A ι κ) (x : Chip S A ι) (y : Chip S A κ) :
    comap f (map f x ⊔ y) = x ⊔ comap f y := by
  apply le_antisymm
  · rw [← read_le,read_comap,read_sup,read_sup,read_map,read_comap]
    intro v hv
    obtain ⟨_,⟨u,hu,rfl⟩,w,hw,h⟩ := Submodule.mem_sup.mp hv
    refine Submodule.mem_sup.mpr ⟨u,hu,v-u,?_,add_sub_cancel ..⟩
    rwa [Submodule.mem_comap,map_sub,← h,add_sub_cancel_left]
  · exact sup_le ((gc f ..).mp le_sup_left) ((gc f).monotone_u le_sup_right)

variable {l : ι → τ} {r : κ → τ} (h : Fork l r)
include h

lemma comap_back (x : Chip S A ι) : comap (back A l) x = pair h x ⊤ := by
  classical
  rw [pair_eq]
  set p := back A l
  apply le_antisymm
  · rw [← read_le,read_comap,read_sup,read_map,read_map,read_top]
    intro v hv
    let m := model S A
    refine Submodule.mem_sup.mpr ⟨_,⟨m.play p v,hv,rfl⟩,_,⟨m.play (back A r) v,trivial,rfl⟩,?_⟩
    have e := congrArg (fun f => m.play f v) (h.split (A := A))
    simp only [map_add,m.play_mul,m.play_one] at e
    exact e
  · rw [← gc p, (gc p).l_sup, ← map_mul, ← map_mul]
    unfold p
    rw [h.ll,h.lr,map_zero,map_one,sup_bot_eq]

lemma nullity_back (z : Chip S A τ) (x : Chip S A ι) :
    z.mass - (z ⊓ comap (back A l) x).mass =
      (map (back A l) z).mass - (map (back A l) z ⊓ x).mass := by
  have a := mass_val z (comap (back A l) x)
  have b := mass_val (map (back A l) z) x
  rw [← comap_map_sup, comap_back h, comap_back h, mass_pair, mass_pair] at a
  rw [comap_back h]
  linarith only [a,b]

lemma mass_section [DecidableEq ι] (c : Wire A ι τ) (e : back A l * c = 1)
    (x : Chip S A ι) : (map c x).mass = x.mass := by
  have a := nullity_back h (map c x) ⊥
  rw [← map_mul,← map_inf_comap,← comap_mul,e,map_one,comap_one,inf_bot_eq,(gc c).l_bot] at a
  simpa using a

lemma nullity_via [DecidableEq ι] (c : Wire A ι τ) (e : back A l * c = 1)
    (x : Chip S A ι) (y : Chip S A κ) :
    x.mass - (x ⊓ comap (back A r * c) y).mass =
      (map (back A r * c) x).mass - (map (back A r * c) x ⊓ y).mass := by
  rw [comap_mul,map_mul,← mass_section h c e x, ← mass_section h c e (x ⊓ _), map_inf_comap]
  exact nullity_back h.swap _ _

omit h in
theorem rank_nullity (f : Wire A ι κ) (x : Chip S A ι) (y : Chip S A κ) :
    x.mass - (x ⊓ comap f y).mass = (map f x).mass - (map f x ⊓ y).mass := by
  classical
  have h := Fork.sum (ι := ι) (κ := κ)
  let c : Wire A ι (ι ⊕ κ) := fwd A (Sum.inl : ι → ι ⊕ κ) +
    fwd A (Sum.inr : κ → ι ⊕ κ) * f
  have e : back A (Sum.inl : _ → ι ⊕ κ) * c = 1 := by
    unfold c
    rw [Matrix.mul_add, ← Matrix.mul_assoc, h.ll, h.lr,
      Matrix.zero_mul, add_zero]
  have a := nullity_via h c e x y
  have e' : back A (Sum.inr : _ → ι ⊕ κ) * c = f := by
    unfold c
    rw [Matrix.mul_add, ← Matrix.mul_assoc, h.rl, h.rr, Matrix.one_mul, zero_add]
  rwa [e'] at a

end Conjectures.Bsd.BookModel.C03.Casting.Chip

end
end
end FromC03CastingNullity

/- C03.Casting.LedgerMap -/
noncomputable section FromC03CastingLedgerMap

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ledger

variable [Cell.ExactTheory]

def map (f : Ribbon X Y) (x : Ledger X) : Ledger Y :=
  mk fun a => Chip.map (f a) (x a)

def comap (f : Ribbon X Y) (y : Ledger Y) : Ledger X :=
  mk fun a => Chip.comap (f a) (y a)

lemma map_apply (f : Ribbon X Y) (x : Ledger X) (a) :
    map f x a = Chip.map (f a) (x a) := rfl

lemma gc (f : Ribbon X Y) : GaloisConnection (map f) (comap f) :=
  fun _ _ => forall_congr' fun a => Chip.gc (f a) _ _

lemma map_unit (x : Ledger X) : map (.unit X) x = x :=
  ext fun _ => Chip.map_one _

lemma map_comp (g : Ribbon Y Z) (f : Ribbon X Y) (x : Ledger X) :
    map (g.comp f) x = map g (map f x) :=
  ext fun _ => Chip.map_mul ..

lemma map_zero (x : Ledger X) : map (0 : Ribbon X Y) x = ⊥ :=
  ext fun _ => Chip.map_zero _

lemma map_sub_le (f g : Ribbon X Y) (x : Ledger X) :
    map (f - g) x ≤ map f x ⊔ map g x :=
  fun _ => Chip.map_sub_le _ _ _

lemma rank_nullity (f : Ribbon X Y) (x : Ledger X) (y : Ledger Y) :
    len x - len (x ⊓ comap f y) = len (map f x) - len (map f x ⊓ y) :=
  ((tally_len _).sub (tally_len _)).same ((tally_len _).sub (tally_len _))
    (fun _ => Chip.rank_nullity ..)

lemma Clean.map {x : Ledger X} (h : x.Clean) (f : Ribbon X Y) :
    (map f x).Clean :=
  fun _ => (h _).map _

lemma cast_map (h : X = Y) {x : Ledger X} {y : Ledger Y}
    (e : ∀ a, Tile.perm (Shape.castSlot h a) (x.tiles a) = y.tiles a) :
    map (.cast h) x = y :=
  tiles_injective <| funext fun a => (Chip.tile_fwd ..).trans (e a)

lemma right_one (x : Ledger X) : map (.cast (mul_one X)) (right x 1) = x :=
  cast_map _ (made_right x 1).right_unit

lemma right_mul (x : Ledger X) (Y Z : Shape c) :
    map (.cast (mul_assoc X Y Z)) (right (right x Y) Z) = right x (Y*Z) :=
  cast_map _ <| Tiling.assoc (made_right x Y) Tiling.zero
    (made_right (right x Y) Z) (made_right x (Y*Z))

lemma Packed.map {X' Y' : Shape c} {s : Bin X Y} {x : Ledger (X*Y)}
    (p : Packed s x) (f : Ribbon X X') (g : Ribbon Y Y') :
    Packed (fun a b d h =>
        Chip.map (Wire.tensor (c.g.zip h) (f a) (g b)) (s a b d h))
      (Ledger.map (f.tensor g) x) :=
  fun _ _ _ h => Chip.Part.map (p h) (X'.cat_inj Y' h) (f.sec g h)

lemma right_map (f : Ribbon X Y) (x : Ledger X) (Z : Shape c) :
    right (map f x) Z = map (f.tensor (.unit Z)) (right x Z) :=
  (packed_right _ Z).same ((packed_right x Z).map f (.unit Z))
    (fun _ _ _ _ => Chip.right_map ..)

lemma passive (x : Ledger X) (g : Ribbon Y Z) :
    map (.tensor (.unit X) g) (right x Y) ≤ right x Z :=
  ((packed_right x Y).map (.unit X) g).le (packed_right x Z)
    (fun _ _ _ _ => Chip.passive _ _ _)

open Grading in
lemma swap (x : Ledger X) (Y : Shape c) :
    map (.braid X Y) (right x Y) = left Y x := by
  refine Packed.unique ?_ (packed_left Y x)
  intro a b d h
  have e : Chip.map (Ribbon.crossing X Y (rev h))
      (Chip.right (c.g.zip (rev h)) (Y.Slot a) (x b)) =
      Chip.left (c.g.zip h) (Y.Slot a) (x b) := Chip.swap ..
  dsimp only
  rw [← e]
  exact Chip.Part.map (packed_right x Y (rev h)) (Y.cat_inj X h)
    (Ribbon.braid_sec X Y (rev h))

end Ledger
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingLedgerMap
