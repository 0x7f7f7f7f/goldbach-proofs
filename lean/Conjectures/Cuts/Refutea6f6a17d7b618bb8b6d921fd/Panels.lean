import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Chart

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.Casting.Plate -/
noncomputable section FromC03CastingPlate

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

structure Plate (A : c.S.F) (a : c.g.G) (I : Slots) where
  row : c.S.X A → Row c.S.X (c.g.R a) I
  ind {x} : IsInd x → IsInd (row x)
  row_len (x) : len (row x) = len x
  row_h (x) : c.S.h (row x) = c.S.h x
  row_zero : row 0 = 0
  row_one : row (anchor 1) = anchor 1
  row_inf (x y) : row (x ⊓ y) = row x ⊓ row y
  row_sup (x y) : row (x ⊔ y) = row x ⊔ row y
  loc (v) : c.S.Y v A → Row (c.S.Y v) (c.g.R a) I
  cap {v : c.P} {t z} : InCap 0 t z → InCap 0 t (loc v z)
  row_charge (v x z) :
    charge (c.S.R v) (row x) (loc v z) = charge (c.S.R v) x z

namespace Plate

def single (g : (Frame.Gate _ A (c.g.R a))) : Plate A a Uno where
  row x := stack Uno fun _ => (Web.act _ g x)
  ind hx := (ind_stack_iff ..).mpr (fun _ => (ind_invariant c.S.X).act g hx)
  row_len _ := by simp [len_stack]
  row_h _ := by simp [c.S.h_stack, c.S.h_act]
  row_zero := by simp
  row_one := by simp
  row_inf _ _ := by simp only [Lat.act_inf, Blocks.stack_inf]
  row_sup _ _ := by simp only [Lat.act_sup, Blocks.stack_sup]
  loc _ z := stack Uno fun _ => (Web.act _ g z)
  cap hz := inCap_stack Uno fun _ => hz.gact g
  row_charge _ _ _ := by simp [Bare.charge_stack, Bare.charge_act]

def wide (g : (Frame.Gate _ A (c.g.R a))) (I : Slots) : Plate ((Frame.box _ (c.S.F.copy I) A)) a I where
  row x := (Web.act _ (((Frame.par _ (c.S.F.id _) g))) x)
  ind hx := (ind_invariant c.S.X).act _ hx
  row_len _ := len_act ..
  row_h _ := c.S.h_act ..
  row_zero := by simp
  row_one := by simp
  row_inf _ _ := Lat.act_inf ..
  row_sup _ _ := Lat.act_sup ..
  loc _ z := (Web.act _ (((Frame.par _ (c.S.F.id _) g))) z)
  cap hz := hz.gact _
  row_charge _ _ _ := c.S.charge_act ..

variable (p : Plate A a I) {x y : c.S.X A}

def chip (hx : IsInd x) : Core a I :=
  Chip.ofRow (ι := I) inferInstance (p.row x) (p.ind hx)

lemma tile_row (hx : IsInd x) (h) :
    (p.chip hx).tile.row h = p.row x := rfl

lemma chip_eq (hx : IsInd x) {z : Core a I}
    (e : p.row x = z.tile.row (by infer_instance)) :
    p.chip hx = z :=
  Chip.tile_injective (Tile.ext_row _ e)

lemma reg_chip (hx : IsInd x) (h : c.S.h x ≠ ⊤) : (p.chip hx).Reg :=
  fun _ => (p.row_h x).trans_ne h

variable (C : Chart X a I)

lemma exists_palette {v : c.P} {t : ℝ} {z : c.S.Y v A} (hz : InCap 0 t z) :
    ∃ (w : Tile (c.S.Y v) (c.g.R a) I) (q : Palette X),
      w.row (by infer_instance) = p.loc v z ∧
      Dye.Part C.lab (Dye.single v w) (q a) ∧
      0 ≤ q ∧ q ≤ Palette.line X v t := by
  let w : Tile (c.S.Y v) (c.g.R a) I :=
    ⟨fun _ => p.loc v z,fun _ => (p.cap hz).capped⟩
  let r := Tile.perm C.lab w
  have k (h) : InCap 0 t (r.row h) := by
    rw [Tile.row_perm]
    exact (p.cap hz).gact _
  let f : Tiling (c.S.Y v) X := atGrade 0 a r
  have e : f a = r := atGrade_self ..
  have m (b) (h) : InCap 0 t ((f b).row h) := by
    obtain rfl := C.only h.some
    rw [e]
    exact k _
  refine ⟨w,Palette.single v f,rfl,?_,?_,Palette.single_mono fun b h => (m b h).2⟩
  · change Dye.Part C.lab _ (Dye.single v (f a))
    rw [e]
    intro i
    by_cases h : i = v
    · subst i
      rw [Dye.hue_single,Dye.hue_single]
      exact Tile.part_perm _ _
    · rw [Dye.hue_single_ne h,Dye.hue_single_ne h]
      exact Tile.part_zero _ C.lab.injective
  · rw [← Palette.single_zero v]
    refine Palette.single_mono fun b h => ?_
    change 0 ≤ _
    rw [← anchor_zero]
    exact (m b h).1

variable [Cell.ExactTheory]

open scoped Classical in
def cut (x : c.S.X A) : Ledger X :=
  if hx : IsInd x then C.cut (p.chip hx) else ⊥

lemma contains (hx : IsInd x) : C.Contains (p.chip hx) (p.cut C x) := by
  rw [cut, dite_eq_left hx]
  exact C.contains _

lemma len_cut (hx : IsInd x) : len (p.cut C x) = Ledger.rk X * len x := by
  rw [(p.contains C hx).len_eq,C.rk,Chip.mass_eq _ (by infer_instance),tile_row,row_len,
    mul_assoc]

lemma deg_cut (hx : IsInd x) (h : c.S.h x ≠ ⊤) :
    Ledger.deg 0 (p.cut C x) = -(Ledger.rk X * (c.S.h x).untopD 0) := by
  have k : Dye.Part C.lab 0 ((0 : Palette X) a) := Dye.part_zero _ C.lab.injective
  rw [(p.contains C hx).deg_eq (p.reg_chip hx h) k,C.rk,
    Chip.deg_eq _ _ (by infer_instance),Dye.ref_zero,tile_row,Stage.val,
    c.S.prize_zero,row_h]
  ring

lemma form {v : c.P} {t : ℝ} {z : c.S.Y v A} (hz : InCap 0 t z) :
    ∃ q, 0 ≤ q ∧ q ≤ Palette.line X v t ∧
      ∀ x, IsInd x → c.S.h x ≠ ⊤ →
        Ledger.deg q (p.cut C x) - Ledger.deg 0 (p.cut C x) =
          c.ν v * Ledger.rk X * charge (c.S.R v) x z := by
  obtain ⟨w,q,r,s,l,u⟩ := p.exists_palette C hz
  refine ⟨q,l,u,?_⟩
  intro x hx h
  have k : Dye.Part C.lab 0 ((0 : Palette X) a) := Dye.part_zero _ C.lab.injective
  rw [(p.contains C hx).deg_eq (p.reg_chip hx h) s,(p.contains C hx).deg_eq (p.reg_chip hx h) k,
    ← mul_sub,Chip.deg_single _ _ _ (by infer_instance),r,tile_row,row_charge,C.rk]
  ring

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Stage.GridTheory]

def stamp : Stamp c.S c.drawing A X.blank where
  neutral := Loom.bare X
  cut := p.cut C
  len_cut := p.len_cut C
  cut_zero := (p.contains C isInd_zero).same C.contains_bot
    (p.chip_eq _ p.row_zero)
  cut_one := (p.contains C isInd_one).same C.contains_top
    (p.chip_eq _ p.row_one)
  cut_inf hx hy := (p.contains C (hx.inf hy)).same
    ((p.contains C hx).inf (p.contains C hy)) (p.chip_eq _ (p.row_inf ..))
  cut_sup hx hy := (p.contains C (hx.sup hy)).same
    ((p.contains C hx).sup (p.contains C hy)) (p.chip_eq _ (p.row_sup ..))
  reg hx h := (p.contains C hx).reg (p.reg_chip hx h)
  deg := p.deg_cut C
  form v t _ z hz := by
    obtain ⟨q,l,u,r⟩ := p.form C hz
    obtain ⟨k,h₁,h₂,h₃⟩ := Loom.form l u
    exact ⟨Palette.twin q,k,h₁,h₂,h₃,fun x hx h =>
      (congrArg (· - Ledger.deg 0 (p.cut C x)) (Palette.cost q _)).trans (r x hx h)⟩

end Plate
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingPlate

/- C03.Casting.Impress -/
noncomputable section FromC03CastingImpress

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

namespace Plate
open Wire

def carried (g : (Frame.Gate _ A B)) (f : (Frame.Gate _ A A)) : (Frame.Gate _ B B) :=
  (Frame.seq _ (Frame.inv _ g) (Frame.seq _ f g))

def loop (g : (Frame.Gate _ A B)) (f : (Frame.Gate _ A A)) : Wire B Uno Uno :=
  line (Equiv.refl _) fun _ => carried g f

def loops (g : (Frame.Gate _ A B)) (I : Slots) (f : I → ((Frame.Gate _ A A))) : Wire B I I :=
  line (Equiv.refl _) fun i => carried g (f i)

lemma deco_ctrl (I : Slots) (f : I → ((Frame.Gate _ A B))) :
    Row.deco (I := I) (J := I) (.refl _) f = c.S.F.ctrl I f :=
  c.S.F.faithful (by simp [Frame.forall_pack, forall_write])

lemma single_act (g : (Frame.Gate _ A (c.g.R a))) (f : (Frame.Gate _ A A)) (x : c.S.X A) :
    (single g).row ((Web.act _ f x)) = (Web.act _ (c.S.F.ctrl Uno (fun _ => carried g f)) ((single g).row x)) := by
  simp only [single, Blocks.ctrl_stack]
  have e : (Frame.seq _ g (carried g f)) = (Frame.seq _ f g) := c.S.F.faithful (by simp [carried])
  simp only [← Web.act_seq,e]

lemma wide_act (g : (Frame.Gate _ A (c.g.R a))) (I : Slots) (f : I → ((Frame.Gate _ A A))) (x) :
    (wide g I).row ((Web.act _ (c.S.F.ctrl I f) x)) =
      (Web.act _ (c.S.F.ctrl I (fun i => carried g (f i))) ((wide g I).row x)) := by
  simp only [wide, ← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack, forall_write, carried])

lemma wide_perm (g : (Frame.Gate _ A (c.g.R a))) (I J : Slots) (e : I ≃ J) (x) :
    (wide g J).row ((Web.act _ (c.S.F.rowsPerm A I J e) x)) =
      (Web.act _ (c.S.F.rowsPerm _ I J e) ((wide g I).row x)) := by
  simp only [wide, ← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack, forall_write])

def drop (I : Slots) : I × Uno ≃ I := Equiv.prodPUnit _

lemma row_stack (g : (Frame.Gate _ A (c.g.R a))) (I : Slots) (x : I → c.S.X A) :
    (wide g I).row (stack I x) =
      Row.lay (K := I) (J := I) (drop I) (fun i => (single g).row (x i)) := by
  simp only [wide,single,Row.lay,Row.layGate,Web.act_seq]
  rw [Frame.rowsFuse,Blocks.fuse_stack,Frame.rowsPerm,Blocks.perm_stack]
  exact (Row.stack_constant_ctrl I g x).symm

lemma row_stack_wide (g : (Frame.Gate _ A (c.g.R a))) (K I : Slots) (x) :
    (wide g (K.prod I)).row ((Web.act _ (c.S.F.rowsFuse A K I) (stack K x))) =
      Row.lay (K := K) (J := K.prod I) (.refl _) (fun k => (wide g I).row (x k)) := by
  simp only [wide,Row.lay]
  rw [Row.stack_constant_ctrl,← Web.act_seq,← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack, forall_write])

variable [Cell.ExactTheory]

lemma cut_map (p : Plate A a I) (q : Plate B a J)
    {x y} (hx : IsInd x) (hy : IsInd y) {m}
    (e : q.row y = (Chip.map m (p.chip hx)).tile.row (by infer_instance))
    (C : Chart X a I) (F : Chart Y a J) :
    q.cut F y = Ledger.map (C.wire F m) (p.cut C x) :=
  (q.contains F hy).same
    ((p.contains C hx).map (C.shows F m)) (q.chip_eq hy e)

lemma cut_loop (g : (Frame.Gate _ A (c.g.R a))) (C : Chart X a Uno) (f : (Frame.Gate _ A A))
    {x} (hx : IsInd x) :
    (single g).cut C ((Web.act _ f x)) =
      Ledger.map (C.wire C (loop g f)) ((single g).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).act f hx) ?_ C C
  unfold loop
  rw [Chip.tile_line,Tile.row_act,tile_row]
  erw [deco_ctrl Uno]
  exact single_act g f x

lemma cut_ctrl (g : (Frame.Gate _ A (c.g.R a))) (C : Chart X a I)
    (f : I → ((Frame.Gate _ A A))) {x} (hx : IsInd x) :
    (wide g I).cut C ((Web.act _ (c.S.F.ctrl I f) x)) =
      Ledger.map (C.wire C (loops g I f)) ((wide g I).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).act _ hx) ?_ C C
  rw [loops,Chip.tile_line,Tile.row_act,tile_row]
  erw [deco_ctrl I]
  exact wide_act g I f x

lemma cut_perm (g : (Frame.Gate _ A (c.g.R a))) (C : Chart X a I) (F : Chart Y a J)
    (e : I ≃ J) {x} (hx : IsInd x) :
    (wide g J).cut F ((Web.act _ (c.S.F.rowsPerm A I J e) x)) =
      Ledger.map (C.wire F (fwd _ e)) ((wide g I).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).act _ hx) ?_ C F
  rw [Chip.tile_fwd,Tile.row_perm,tile_row]
  exact wide_perm g I J e x

lemma cut_mix (g : (Frame.Gate _ A (c.g.R a))) (C : Chart X a I)
    [DecidableEq I] (f : I.GLQ) {x} (hx : IsInd x) :
    (wide g I).cut C (mix I f x) =
      Ledger.map (C.wire C (mixer _ I f)) ((wide g I).cut C x) := by
  refine cut_map _ _ hx ((ind_invariant _).mix I f hx) ?_ C C
  rw [Chip.row_map_mixer I,tile_row]
  exact (Blocks.mix_act I f g x).symm

lemma cut_lay (K : Slots)
    (p : Plate A a I) (q : Plate B a J) (e : K × I ≃ J)
    {x : K → c.S.X A} (hx : ∀ k, IsInd (x k))
    {y : c.S.X B} (hy : IsInd y)
    (r : q.row y = Row.lay (K := K) (J := J) e (fun k => p.row (x k)))
    (C : Chart X a I) (F : Chart Y a J) :
    q.cut F y = Finset.univ.sup (fun k =>
      Ledger.map (C.wire F (fwd _ (fun i => e (k,i)))) (p.cut C (x k))) := by
  let l (k) (i) := e (k,i)
  have dl : Divides l :=
    { inj := fun _ _ _ h => (Prod.mk.inj (e.injective h)).2
      eq := fun h => (Prod.mk.inj (e.injective h)).1
      cover := by
        intro j
        obtain ⟨⟨k,i⟩,rfl⟩ := e.surjective j
        exact ⟨k,i,rfl⟩ }
  refine (q.contains F hy).same
    (Contains.fsup (fun k => (p.contains C (hx k)).map (C.shows F (fwd _ (l k)))) _) ?_
  rw [← Chip.pack_finite dl]
  apply Chip.test_eq
  intro j
  obtain ⟨k,t⟩ := dl.cover j
  refine ⟨_,_,l k,_,t,?_,Chip.part_pack dl (fun i => p.chip (hx i)) k⟩
  intro _
  rw [tile_row,tile_row,r]
  exact Row.piece_lay (K := K) (I := I) (J := J) e _
    (fun i => (p.ind (hx i)).cap.capped) k

def inc (a : c.g.G) (I : Slots) (i : I) : Wire (c.g.R a) Uno I :=
  fwd _ (fun _ => i)

def pr (a : c.g.G) (I : Slots) (i : I) : Wire (c.g.R a) I Uno :=
  back _ (fun _ => i)

def block (a : c.g.G) (K I : Slots) (k : K) :
    Wire (c.g.R a) I (K.prod I) :=
  fwd _ (fun i => (k,i))

lemma cut_stack (g : (Frame.Gate _ A (c.g.R a))) (C : Chart X a Uno) (F : Chart Y a I)
    {x} (hx : ∀ i, IsInd (x i)) :
    (wide g I).cut F (stack I x) = Finset.univ.sup (fun i =>
      Ledger.map (C.wire F (inc a I i)) ((single g).cut C (x i))) :=
  cut_lay I (single g) (wide g I) (drop I)
    hx ((ind_stack_iff ..).mpr hx) (row_stack g I x) C F

lemma cut_block (g : (Frame.Gate _ A (c.g.R a))) (K : Slots) (C : Chart X a I)
    (F : Chart Y a (K.prod I)) {x} (hx : ∀ k, IsInd (x k)) :
    (wide g (K.prod I)).cut F ((Web.act _ (c.S.F.rowsFuse A K I) (stack K x))) = Finset.univ.sup (fun k =>
      Ledger.map (C.wire F (block a K I k)) ((wide g I).cut C (x k))) :=
  cut_lay K (wide g I) (wide g (K.prod I)) (.refl _) hx
    ((ind_invariant c.S.X).act (c.S.F.rowsFuse A K I) ((ind_stack_iff K x).mpr hx))
    (row_stack_wide g K I x) C F

end Plate
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingImpress

/- C03.Casting.Panel -/
noncomputable section FromC03CastingPanel

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

namespace Plate

open Wire

lemma loop_apply (g : (Frame.Gate _ A B)) (f : (Frame.Gate _ A A)) (i j) :
    loop g f i j = bead (carried g f) := by
  rw [loop,line_apply,ite_eq_left (Subsingleton.elim ..)]

lemma loop_id (g : (Frame.Gate _ A B)) :
    loop g (c.S.F.id A) = 1 := by
  ext i j : 1
  rw [loop_apply,Matrix.one_apply,ite_eq_left (Subsingleton.elim ..)]
  simp [carried]

lemma loop_seq (g : (Frame.Gate _ A B)) (f h : (Frame.Gate _ A A)) :
    loop g ((Frame.seq _ f h)) = loop g h * loop g f := by
  simp only [loop,line_comp]
  congr 1
  funext i
  exact c.S.F.faithful (by simp [carried])

lemma pr_inc (a : c.g.G) (I : Slots) (i) :
    pr a I i * inc a I i = 1 :=
  back_fwd _ (Function.injective_of_subsingleton _)

lemma pr_inc_ne (a : c.g.G) (I : Slots) (i j) (h : i ≠ j) :
    pr a I i * inc a I j = 0 :=
  back_fwd_disjoint _ _ (fun _ _ => h)

lemma split (a : c.g.G) (I : Slots) [DecidableEq I] :
    ∑ i, inc a I i * pr a I i = 1 := by
  ext j k : 1
  simp [Matrix.sum_apply,Matrix.mul_apply,inc,pr,fwd_apply,back_apply,mul_ite,Matrix.one_apply]

lemma loops_inc (g : (Frame.Gate _ A (c.g.R a))) (I : Slots) (f : I → ((Frame.Gate _ A A))) (i) :
    loops g I f * inc a I i = inc a I i * loop g (f i) := by
  simp [loops,inc,fwd,loop,line_comp]

lemma pr_mix_inc (a : c.g.G) (I : Slots) [DecidableEq I] (g : I.GLQ) (i j) :
    pr a I i * (mixer (c.g.R a) I g * inc a I j) = (g (Pi.single j 1) i) • (1 : Wire (c.g.R a) Uno Uno) := by
  ext k l : 1
  rw [pr,inc,back_mul,mul_fwd,mixer_apply,Matrix.smul_apply,
    Matrix.one_apply,ite_eq_left (Subsingleton.elim ..),Algebra.smul_def,mul_one]

lemma perm_inc (a : c.g.G) (I J : Slots) (e : I ≃ J) (i) :
    fwd _ e * inc a I i = inc a J (e i) :=
  fwd_comp ..

lemma block_inc (a : c.g.G) (K I : Slots) (k i) :
    block a K I k * inc a I i = inc a (K.prod I) (k,i) :=
  fwd_comp ..

end Plate

namespace Loom

open Plate

def token (a : c.g.G) : c.studio.Obj :=
  (Shape.dot a).blank

def col (a : c.g.G) (I : Slots) : Column (token a) I where
  C := (column a I).blank
  inc i := (spot a).wire (spread a I) (inc a I i)
  pr i := (spread a I).wire (spot a) (pr a I i)
  pr_inc i :=
    (((spread a I).shows (spot a) _).comp ((spot a).shows _ _)).same
      ((spot a).shows_unit) (pr_inc a I i)
  pr_inc_ne i j h :=
    (((spread a I).shows (spot a) _).comp ((spot a).shows _ _)).same
      ((spot a).shows_zero _) (pr_inc_ne a I i j h)
  sum := by
    classical
    exact (Shows.sum (fun i =>
        ((spot a).shows (spread a I) (inc a I i)).comp
          ((spread a I).shows (spot a) (pr a I i))) Finset.univ).same
      ((spread a I).shows_unit) (Plate.split a I)

lemma shows_inc (a : c.g.G) (I : Slots) (i) :
    (spot a).Shows (spread a I) (inc a I i) ((col a I).inc i) :=
  (spot a).shows _ _

lemma shows_pr (a : c.g.G) (I : Slots) (i) :
    (spread a I).Shows (spot a) (pr a I i) ((col a I).pr i) :=
  (spread a I).shows _ _

def endo (g : (Frame.Gate _ A (c.g.R a))) (f : (Frame.Gate _ A A)) :
    c.studio.Hom (token a) (token a) :=
  (spot a).wire (spot a) (loop g f)

lemma shows_endo (g : (Frame.Gate _ A (c.g.R a))) (f : (Frame.Gate _ A A)) :
    (spot a).Shows (spot a) (loop g f) (endo g f) :=
  (spot a).shows _ _

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]

def panel (g : (Frame.Gate _ A (c.g.R a))) : Panel c.S c.drawing A (token a) where
  raw := (single g).stamp (spot a)
  col := col a
  slots I := (wide g I).stamp (spread a I)
  act := endo g
  act_id := (shows_endo g _).same ((spot a).shows_unit) (loop_id g)
  act_seq f h :=
    (shows_endo g _).same ((shows_endo g h).comp (shows_endo g f)) (loop_seq ..)
  raw_act f := cut_loop g (spot a) f
  cut_ctrl I f := by
    have s := (spread a I).shows (spread a I) (loops g I f)
    exact ⟨_,fun i => (s.comp (shows_inc a I i)).same
      ((shows_inc a I i).comp (shows_endo g (f i))) (loops_inc g I f i),
      fun _ => cut_ctrl g (spread a I) f⟩
  cut_mix I _ f := by
    have s := (spread a I).shows (spread a I) (mixer _ I f)
    exact ⟨_,fun i j => ((shows_pr a I i).comp (s.comp (shows_inc a I j))).same
      ((spot a).shows_scal _) (pr_mix_inc a I f i j),
      fun _ => cut_mix g (spread a I) f⟩
  cut_perm I J e := by
    have s := (spread a I).shows (spread a J) (Wire.fwd _ e)
    exact ⟨_,fun i => (s.comp (shows_inc a I i)).same
      (shows_inc a J (e i)) (perm_inc a I J e i),
      fun _ => cut_perm g (spread a I) (spread a J) e⟩
  raw_stack I := cut_stack g (spot a) (spread a I)
  cut_stack K I := by
    have s (k) := (spread a I).shows (spread a (K.prod I)) (block a K I k)
    exact ⟨fun k => (spread a I).wire (spread a (K.prod I)) (block a K I k),
      fun k i => ((s k).comp (shows_inc a I i)).same
        (shows_inc a (K.prod I) (k,i)) (block_inc a K I k i),
      fun _ => cut_block g K (spread a I) (spread a (K.prod I))⟩

end Loom
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingPanel

/- C03.Casting.Fusion -/
noncomputable section FromC03CastingFusion

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}
variable {I J K L : Slots} {A B D : c.S.F}
open Chart

def Fused (g : (Frame.Gate _ A (c.g.R a))) (h : (Frame.Gate _ B (c.g.R b))) (k : (Frame.Gate _ D (c.g.R d)))
    (p : a*b=d) (z : (Frame.Gate _ (Frame.box _ A B) D)) :=
  (Frame.seq _ (Frame.par _ g h) (c.g.zip p)) = (Frame.seq _ z k)

namespace Fused
open Plate Wire Grading

lemma drop_pr (p : a*b=d) (I : Slots) (i) :
    pr d I i * fwd (c.g.R d) (drop I) =
      fwd (c.g.R d) (drop Uno) * Wire.tensor (c.g.zip p) (pr a I i) (1 : Wire (c.g.R b) Uno Uno) := by
  have e : (1 : Wire (c.g.R b) Uno Uno) = back _ id :=
    (back_equiv (Equiv.refl _)).trans fwd_id |>.symm
  have t (J : Slots) : fwd (c.g.R d) (drop J) = back _ (drop J).symm :=
    (back_equiv (drop J).symm).symm
  rw [e,t I,t Uno,pr,pr,tensor_back,back_comp,back_comp]
  rfl

variable {g : (Frame.Gate _ A (c.g.R a))} {h : (Frame.Gate _ B (c.g.R b))} {k : (Frame.Gate _ D (c.g.R d))}
  {p : a*b=d} {z : (Frame.Gate _ (Frame.box _ A B) D)} {z' : (Frame.Gate _ (Frame.box _ B A) D)}
  (m : Fused g h k p z)

include m

lemma coord (ω x y) :
    c.S.F.eval k ω (c.S.F.eval z ω (c.S.F.pack (x,y))) =
      c.S.F.eval (c.g.zip p) ω (c.S.F.pack (c.S.F.eval g ω x,c.S.F.eval h ω y)) := by
  unfold Fused at m
  simpa using congrArg (fun w => c.S.F.eval w ω (c.S.F.pack (x,y))) m.symm

lemma carried_par (u : (Frame.Gate _ A A)) (v : (Frame.Gate _ B B)) :
    carried k ((Frame.seq _ (Frame.inv _ z) (Frame.seq _ (Frame.par _ u v) z))) =
      parallel (c.g.zip p) (carried g u) (carried h v) := by
  apply c.S.F.faithful
  intro ω
  rw [(c.S.F.eval k ω).surjective.forall,(c.S.F.eval z ω).surjective.forall,Frame.forall_pack]
  intro x y
  simp [carried]
  rw [m.coord,m.coord]
  simp [parallel]

lemma carried_swap (m' : Fused h g k (rev p) z') :
    carried k ((Frame.seq _ (Frame.inv _ z) (Frame.seq _ (c.S.F.swap _ _) z'))) = c.g.twist p := by
  apply c.S.F.faithful
  intro ω
  rw [(c.S.F.eval k ω).surjective.forall,(c.S.F.eval z ω).surjective.forall,Frame.forall_pack]
  intro x y
  simp [carried]
  rw [m'.coord,m.coord]
  simp [Grading.twist]

lemma loop_par (u : (Frame.Gate _ A A)) (v : (Frame.Gate _ B B)) :
    loop k ((Frame.seq _ (Frame.inv _ z) (Frame.seq _ (Frame.par _ u v) z))) * fwd (c.g.R d) (drop Uno) =
      fwd (c.g.R d) (drop Uno) * Wire.tensor (c.g.zip p) (loop g u) (loop h v) := by
  simp [loop,fwd,tensor_line,line_comp,m.carried_par]

lemma loop_swap (m' : Fused h g k (rev p) z') :
    loop k ((Frame.seq _ (Frame.inv _ z) (Frame.seq _ (c.S.F.swap _ _) z'))) * fwd (c.g.R d) (drop Uno) =
      fwd (c.g.R d) (drop Uno) * line (Equiv.prodComm Uno Uno) (fun _ => c.g.twist p) := by
  simp [loop,fwd,line_comp,m.carried_swap m']

lemma row_right (x : c.S.X A) :
    (single k).row ((Web.act _ z (((Web.ten _ x 0))))) =
      Row.side (c.g.zip p) ((single g).row x) 0 := by
  have t := c.S.X.act_par g h x 0
  rw [show (Web.act _ h (0 : c.S.X B)) = 0 by simp] at t
  have e : (Web.act _ k (((Web.act _ z (((Web.ten _ x 0))))))) =
      (Web.act _ (c.g.zip p) (((Web.ten _ (((Web.act _ g x))) 0)))) := by
    rw [← t,← Web.act_seq,← Web.act_seq,m]
  simp only [single,e,Row.side,Row.sideGate,Web.act_seq]
  rw [Blocks.stack_ten,← Row.stack_constant_ctrl]

lemma row_right_wide (I : Slots) (x : Row c.S.X A I) :
    (wide k I).row (Row.side z x 0) =
      Row.side (c.g.zip p) ((wide g I).row x) 0 := by
  have t := c.S.X.act_par ((Frame.par _ (c.S.F.id (c.S.F.copy I)) g)) h x 0
  rw [show (Web.act _ h (0 : c.S.X B)) = 0 by simp] at t
  simp only [wide,Row.side]
  rw [← t,← Web.act_seq,← Web.act_seq]
  congr 1
  exact c.S.F.faithful (by simp [Frame.forall_pack,forall_write,m.coord])

end Fused

namespace Plate

open Wire
variable [Cell.ExactTheory]

lemma map_of_part (e : I ≃ J) {x : Core a I} {y : Core a J}
    (p : Chip.Part e.symm y x) : y = Chip.map (fwd _ e) x := by
  have z := Tile.Part.trans p (part_fwd e x)
  simp only [Equiv.apply_symm_apply] at z
  exact Chip.test_eq fun j =>
    ⟨_,_,id,y,⟨j,rfl⟩,Tile.part_refl _,z⟩

lemma right_drop (P : Plate A a I) (Q : Plate D d I)
    {x y} (hx : IsInd x) (hy : IsInd y)
    (p : a*b=d) (e : Q.row y = Row.side (c.g.zip p) (P.row x) 0) :
    Q.chip hy = Chip.map (fwd _ (drop I)) (Chip.right (c.g.zip p) Uno (P.chip hx)) := by
  apply map_of_part (I := I.prod Uno) (J := I)
  intro _
  rw [Chip.tile_right, Tile.row_tensor,tile_row,tile_row,Tile.row_zero]
  change Row.Piece (I := I) (J := I.prod Uno) _ _
    (Row.tensor (I := I) (J := Uno) (c.g.zip p) (P.row x) 0)
  rw [Row.tensor_zero_right,← e]
  exact Row.piece_lay (K := Uno) (I := I) (J := I.prod Uno)
    (Equiv.prodComm ..) (fun _ => Q.row y) (fun _ => (Q.ind hy).cap.capped) ()

lemma cut_drop (P : Plate A a I) (Q : Plate D d I)
    {x y} (hx : IsInd x) (hy : IsInd y)
    (p : a*b=d) (e : Q.row y = Row.side (c.g.zip p) (P.row x) 0)
    (C : Chart X a I) (C' : Chart Y b Uno) (F : Chart Z d I)
    {f} (s : (C.prod C' p).Shows F (fwd _ (drop I)) f) :
    Q.cut F y = Ledger.map f (Ledger.right (P.cut C x) Y) :=
  (Q.contains F hy).same (((P.contains C hx).right C' p).map s)
    (right_drop P Q hx hy p e)

end Plate

namespace Loom

open Plate Wire Grading

lemma token_mul (p : a*b=d) : token a * token b = token d :=
  Shape.blank_mul (Shape.dot_mul p)

lemma shows_token_mul (p : a*b=d) :
    ((spot a).prod (spot b) p).Shows (spot d) (fwd _ (drop Uno))
      (c.studio.transport (token_mul p)) := by
  rw [transport]
  exact shows_cast _ _ (Shape.dot_mul p) (drop Uno) (fun _ => (Shape.spot_eq _).symm)

variable {g : (Frame.Gate _ A (c.g.R a))} {h : (Frame.Gate _ B (c.g.R b))} {k : (Frame.Gate _ D (c.g.R d))}
  {p : a*b=d} {z : (Frame.Gate _ (Frame.box _ A B) D)} {z' : (Frame.Gate _ (Frame.box _ B A) D)}
  (m : Fused g h k p z)

include m

lemma endo_par (u : (Frame.Gate _ A A)) (v : (Frame.Gate _ B B)) :
    c.studio.comp (endo k ((Frame.seq _ (Frame.inv _ z) (Frame.seq _ (Frame.par _ u v) z))))
        (c.studio.transport (token_mul p)) =
      c.studio.comp (c.studio.transport (token_mul p))
        (c.studio.tensor (endo g u) (endo h v)) :=
  ((shows_endo k _).comp (shows_token_mul p)).same
    ((shows_token_mul p).comp ((shows_endo g u).tensor p (shows_endo h v)))
    (m.loop_par u v)

lemma endo_swap (m' : Fused h g k (rev p) z') :
    c.studio.comp (endo k ((Frame.seq _ (Frame.inv _ z) (Frame.seq _ (c.S.F.swap _ _) z'))))
        (c.studio.transport (token_mul p)) =
      c.studio.comp (c.studio.transport (token_mul (rev p)))
        (c.studio.braid (token a) (token b)) :=
  ((shows_endo k _).comp (shows_token_mul p)).same
    ((shows_token_mul (rev p)).comp (shows_braid (spot a) (spot b) p))
    (m.loop_swap m')

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]

lemma panel_right {x} (hx : IsInd x) :
    (panel k).raw.cut ((Web.act _ z (((Web.ten _ x 0))))) =
      c.carpet.map (c.studio.transport (token_mul p))
        (c.carpet.right ((panel g).raw.cut x) (token b)) :=
  cut_drop (single g) (single k) hx
    ((ind_invariant _).act z (Screen.ind_l hx))
    p (m.row_right x) (spot a) (spot b) (spot d) (shows_token_mul p)

lemma slots_right (I : Slots) :
    ∃ f : c.studio.Hom (((panel g).col I).C * token b) ((panel k).col I).C,
      (∀ i, c.studio.comp (((panel k).col I).pr i) f =
        c.studio.comp (c.studio.transport (token_mul p))
          (c.studio.tensor (((panel g).col I).pr i) (c.studio.id (token b)))) ∧
      ∀ x : Row c.S.X A I, IsInd x →
        ((panel k).slots I).cut (Row.side z x 0) =
          c.carpet.map f (c.carpet.right (((panel g).slots I).cut x) (token b)) := by
  have s := ((spread a I).prod (spot b) p).shows (spread d I) (fwd _ (drop I))
  exact ⟨_,
    fun i => ((shows_pr d I i).comp s).same
      ((shows_token_mul p).comp ((shows_pr a I i).tensor p (spot b).shows_unit))
      (Fused.drop_pr p I i),
    fun x hx => cut_drop (wide g I) (wide k I) hx
      ((ind_invariant _).act (Row.sideGate z I) (Screen.ind_l hx))
      p (m.row_right_wide I x) (spread a I) (spot b) (spread d I) s⟩

end Loom

lemma Grading.Powers.fuses (p : c.g.Powers A) (n m k : ℕ) (e : n+m=k) :
    Fused (p.gate n) (p.gate m) (p.gate k) (p.mul n m k e) (powGlue A n m k e) :=
  p.glue n m k e

namespace Loom

variable [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]

def series (p : c.g.Powers A) : Series c.S c.drawing A where
  B n := token (p.a n)
  panel n := panel (p.gate n)
  one := congrArg token p.one
  mul n m k e := token_mul (p.mul n m k e)
  rk := (Ledger.rk_dot _).trans (p.weight 1)
  act_par n m k e := endo_par (p.fuses n m k e)
  act_swap n m k e := endo_swap (p.fuses n m k e)
    (p.fuses m n k ((Nat.add_comm ..).trans e))
  raw_right n m k e := panel_right (p.fuses n m k e)
  cut_right I n m k e := slots_right (p.fuses n m k e) I

theorem pattern (c : Loom) : Pattern c.S c.drawing where
  panel A := by
    obtain ⟨a,h,⟨g⟩⟩ := c.g.letter A
    exact ⟨token a,(Ledger.rk_dot a).trans h,⟨panel g⟩⟩
  series A := (c.g.powers A).map series

end Loom
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingFusion

/- C03.Casting.AssemblyTask -/
noncomputable section FromC03CastingAssemblyTask

section
namespace Conjectures.Bsd.BookModel.C03.Casting

open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {We : Type} {ν : We → ℝ}

structure Material (S : Stage ν) where
  grading : Grading S.F
  gen (A d) : Glass S.X A d
  loc (v A d) : Glass (S.Y v) A d
  robust : Robust S
  trimmed : S.Trimmed

lemma materialExists [Cell.ExactTheory] (S : Stage ν) (h : S.Refined) :
    Nonempty (Material S) :=
  ⟨(Grading.exists_grading _).some,
   fun A d => (has_glass h.windows.gen h.corner A d).some,
   fun v A d => (has_glass (h.windows.loc v) (h.corner_loc v) A d).some,
   h.robust, h.trimmed⟩

class Assembly : Prop where
  produce [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory] [Stage.GridTheory]
    {We : Type} {ν : We → ℝ}
    {S : Stage ν} (m : Material S) :
    ∃ (U : Studio) (P : Carpet U) (D : Drawing P ν), Pattern S D

theorem patternTheory [RecognitionAPI.{1}] [CutAPI.{1}] [Cell.ExactTheory]
    [Stage.GridTheory] [Assembly] : PatternTheory where
  produce S h := Assembly.produce (materialExists S h).some

end Conjectures.Bsd.BookModel.C03.Casting

end
end FromC03CastingAssemblyTask
