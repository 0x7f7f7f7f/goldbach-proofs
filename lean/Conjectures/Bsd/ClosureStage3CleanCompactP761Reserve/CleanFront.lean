import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Propagation
import Conjectures.Bsd.ClosureStage3CleanCompactP761Reserve.Rows

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   Stage 3 compact reserve. -/

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM Pencil and C07. Proofs adapted from the corresponding
   ClosureVmarkPenRawexExtension, S3V5C07ProdAct and S3V6MaskExtend modules.
   Use the common category and evaluation declarations already loaded by Direct. -/

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Koszul columns and rows for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen

variable {T : Tower} {C : Sheet}
variable (F : Pen T C) (u d : HMat ℕ) (s t : T.A)

theorem map_mem (u v s) (x : C.El) :
    F.map u v s x ∈ (F.obj v).full := (F.map_on ..).apply_mem x

theorem src_col : (F.col u d s t).src = F.obj u := F.src_map ..

theorem tgt_col :
    (F.col u d s t).tgt = HasPlus.plus (F.obj (u+d)) (F.obj (u+d)) := by
  rw [col, Arr.tgt_pair, tgt_map, tgt_map]
  rfl

theorem src_row :
    (F.row u d s t).src = HasPlus.plus (F.obj (u+d)) (F.obj (u+d)) := by
  rw [row, Arr.src_copair, Arr.src_neg, src_map, src_map]

theorem tgt_row :
    (F.row u d s t).tgt = F.obj (u+d+d) := F.tgt_map ..

theorem col_apply (x : C.El) :
    F.col u d s t x =
    (F.obj (u+d)).zip (F.obj (u+d)) (F.map u (u+d) s x) (F.map u (u+d) t x) :=
  (F.map_on ..).pair_apply (F.map_on ..) x

theorem fst_col :
    ((F.obj (u+d)).fst (F.obj (u+d))).comp (F.col u d s t) = F.map u (u+d) s := by
  simpa only [col, tgt_map] using Arr.fst_comp_pair (F.map u (u+d) s) (F.map u (u+d) t)

theorem snd_col :
    ((F.obj (u+d)).snd (F.obj (u+d))).comp (F.col u d s t) = F.map u (u+d) t := by
  simpa only [col, tgt_map] using Arr.snd_comp_pair (f := F.map u (u+d) s)
    (g := F.map u (u+d) t) rfl rfl (by simp)

theorem row_zip (x y : C.El) :
    F.row u d s t ((F.obj (u+d)).zip (F.obj (u+d)) x y) =
    -F.map (u+d) (u+d+d) t x + F.map (u+d) (u+d+d) s y := by
  rw [row, Arr.copair_zip (by simp) (by simp) (by simp), Arr.neg_apply]

theorem row_zip_eq_zero (x y : C.El) :
    F.row u d s t ((F.obj (u+d)).zip (F.obj (u+d)) x y) = 0 ↔
    F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y := by
  rw [row_zip, neg_add_eq_zero]

variable {F u d s t}

theorem row_epi_iff :
    (F.row u d s t).Epi ↔
    ∀ z ∈ (F.obj (u+d+d)).full,
      ∃ x ∈ (F.obj (u+d)).full, ∃ y ∈ (F.obj (u+d)).full,
      F.map (u+d) (u+d+d) s x + F.map (u+d) (u+d+d) t y = z := by
  rw [Arr.epi_iff, tgt_row, src_row]
  constructor
  · intro h z hz
    obtain ⟨p, hp, rfl⟩ := h hz
    obtain ⟨y, hy, x, hx, rfl⟩ := Ob.exists_zip hp
    exact ⟨x, hx, -y, Cut.neg_mem _ hy, by rw [map_neg, row_zip, add_comm]⟩
  · intro h z hz
    obtain ⟨x, _, y, _, rfl⟩ := h z hz
    exact ⟨_, Ob.zip_mem (-y) x, by rw [row_zip, map_neg, neg_neg, add_comm]⟩

theorem Act.map_square (h : F.Act) {u v v' w s t}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hv' : v' ∈ F.dom) (hw : w ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v'-u)) (par : w-v = v'-u) :
    (F.map v w t).comp (F.map u v s) = (F.map v' w s).comp (F.map u v' t) := by
  have par' : w-v' = v-u :=
    sub_eq_iff_eq_add.mpr (by calc
      w = (w-v)+v := (sub_add_cancel ..).symm
      _ = (v-u)+v' := by rw [par]; abel)
  rw [h.map_comp hu hv hw hs (par.symm ▸ ht),
      h.map_comp hu hv' hw ht (par'.symm ▸ hs), mul_comm]

theorem RawEx.rawLex (h : F.RawEx) : F.RawLex := by
  refine { h with exists_lex := ?_ }
  intro i hi
  obtain ⟨q, s, t, hq, hp, he⟩ := h.exists_ex hi
  exact ⟨q, s, t, hq, hp, fun u hu => ⟨(he u hu).mono, (he u hu).toExact⟩⟩

end Conjectures.Bsd.TowerUnified.Pen

namespace Conjectures.Bsd.RadcomMegaC07C08.PenExt

open Conjectures.Bsd.TowerUnified.Pen

variable {T : Tower} {C : Sheet} {F : Pen T C} {u d : HMat ℕ} {s t : T.A}

theorem LexAt.inj (h : LexAt F u d s t) {x x' : C.El}
    (hx : x ∈ (F.obj u).full) (hx' : x' ∈ (F.obj u).full)
    (hs : F.map u (u+d) s x = F.map u (u+d) s x')
    (ht : F.map u (u+d) t x = F.map u (u+d) t x') : x = x' :=
  h.mono.inj (by rwa [src_col]) (by rwa [src_col]) (by rw [col_apply, col_apply, hs, ht])

theorem LexAt.lift (h : LexAt F u d s t) {x y : C.El}
    (hx : x ∈ (F.obj (u+d)).full) (hy : y ∈ (F.obj (u+d)).full)
    (he : F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y) :
    ∃ z ∈ (F.obj u).full, F.map u (u+d) s z = x ∧ F.map u (u+d) t z = y := by
  have hm : (F.obj (u+d)).zip (F.obj (u+d)) x y ∈ (F.row u d s t).src.full := by
    rw [src_row]
    exact Ob.zip_mem x y
  have hk := Arr.mem_ker.mpr ⟨hm, (row_zip_eq_zero ..).mpr he⟩
  rw [← h.exact.eq] at hk
  obtain ⟨z, hz, eq⟩ := Arr.mem_im.mp hk
  rw [src_col] at hz
  rw [col_apply, Ob.zip_eq_iff (map_mem ..) (map_mem ..) hx hy] at eq
  exact ⟨z, hz, eq⟩

end Conjectures.Bsd.RadcomMegaC07C08.PenExt

end

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Testing exactness and reaching high tails for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen.Proof
open HMat
variable {T : Tower} {C : Sheet} {X : C.Ob} {F : Pen T C}
  {D : Set (HMat ℕ)} {u d : HMat ℕ} {s t : T.A}

/-! Arrow test for a pencil -/

theorem col_cancel (h : LexAt F u d s t) {a b : C.Arr}
    (ha : Arr.On a X (F.obj u)) (hb : Arr.On b X (F.obj u))
    (hs : (F.map u (u+d) s).comp a = (F.map u (u+d) s).comp b)
    (ht : (F.map u (u+d) t).comp a = (F.map u (u+d) t).comp b) :
    a = b := by
  apply h.mono.cancel (ha.tgt.trans (F.src_col ..).symm) (hb.tgt.trans (F.src_col ..).symm)
  rw [col, Arr.pair_comp (by simp), Arr.pair_comp (by simp), hs, ht]

theorem pair_ker {a b : C.Arr}
    (ha : Arr.On a X (F.obj (u+d))) (hb : Arr.On b X (F.obj (u+d))) :
    (a.pair b).im ≤ (F.row u d s t).ker ↔
    (F.map (u+d) (u+d+d) t).comp a = (F.map (u+d) (u+d+d) s).comp b := by
  constructor
  · intro h
    refine Arr.ext (ha.src.trans hb.src.symm) (by simp) (fun x => ?_)
    have hx := (Arr.mem_ker.mp (h ((a.pair b).apply_mem_im x))).2
    rwa [ha.pair_apply hb, row_zip_eq_zero] at hx
  · intro h z hz
    obtain ⟨x,-,rfl⟩ := Arr.mem_im.mp hz
    refine Arr.mem_ker.mpr ⟨by rw [src_row, ha.pair_apply hb]; exact Ob.zip_mem _ _, ?_⟩
    rw [ha.pair_apply hb, row_zip_eq_zero]
    exact Arr.congr_apply h x

theorem col_lift (h : LexAt F u d s t) {a b : C.Arr}
    (ha : Arr.On a X (F.obj (u+d))) (hb : Arr.On b X (F.obj (u+d)))
    (he : (F.map (u+d) (u+d+d) t).comp a = (F.map (u+d) (u+d+d) s).comp b) :
    ∃ g, (Arr.On g X (F.obj u)) ∧
      (F.map u (u+d) s).comp g = a ∧ (F.map u (u+d) t).comp g = b := by
  have hker := (pair_ker ha hb).mpr he
  rw [← h.exact.eq] at hker
  obtain ⟨g,hg,e⟩ := (Arr.exists_comp_eq_iff h.mono (f := a.pair b) (by rw [Arr.tgt_pair, ha.tgt, hb.tgt, tgt_col]; rfl)).mpr hker
  refine ⟨g,⟨hg.src.trans ha.src, hg.tgt.trans (F.src_col ..)⟩,?_,?_⟩
  · rw [← F.fst_col u d s t, Arr.comp_assoc, e]
    simpa only [ha.tgt, hb.tgt] using Arr.fst_comp_pair a b
  · rw [← F.snd_col u d s t, Arr.comp_assoc, e]
    simpa only [ha.tgt, hb.tgt] using Arr.snd_comp_pair rfl rfl (ha.src.trans hb.src.symm)

section
variable [C.Reg]

theorem test_mono {X : C.Ob} {f : C.Arr} (hf : f.src = X)
    (test : ∀ Z a b, (Arr.On a Z X) → (Arr.On b Z X) → f.comp a = f.comp b → a = b) :
    f.Mono := by
  subst X
  have hi := f.src.incl_on f.ker
  have im := Ob.im_incl f.ker_le_full
  exact im.symm.trans ((Arr.eq_zero_iff_im hi).mp (test _ _ _ hi ⟨rfl,rfl⟩ (by
    rw [Arr.comp_zero]
    exact (Arr.comp_eq_zero_iff hi.tgt).mpr im.le)))

theorem test_lex (hf : F.Act) (hu : u ∈ F.dom) (hv : u+d ∈ F.dom)
    (hw : u+d+d ∈ F.dom) (p : T.Pencil d s t)
    (cancel : ∀ X a b, (Arr.On a X (F.obj u)) → (Arr.On b X (F.obj u)) →
      (F.map u (u+d) s).comp a = (F.map u (u+d) s).comp b →
      (F.map u (u+d) t).comp a = (F.map u (u+d) t).comp b → a = b)
    (lift : ∀ X a b, (Arr.On a X (F.obj (u+d))) → (Arr.On b X (F.obj (u+d))) →
      (F.map (u+d) (u+d+d) t).comp a = (F.map (u+d) (u+d+d) s).comp b →
      ∃ g, (F.map u (u+d) s).comp g = a ∧ (F.map u (u+d) t).comp g = b) :
    LexAt F u d s t := by
  refine ⟨test_mono (F.src_col ..) ?_, by rw [tgt_col, src_row], le_antisymm ?_ ?_⟩
  · intro X a b ha hb he
    refine cancel X a b ha hb ?_ ?_
    · rw [← F.fst_col u d s t, Arr.comp_assoc, he, ← Arr.comp_assoc]
    · rw [← F.snd_col u d s t, Arr.comp_assoc, he, ← Arr.comp_assoc]
  · exact (pair_ker (F.map_on ..) (F.map_on ..)).mpr
      (hf.map_square hu hv hv hw (p.left_at u) (p.right_at u) (by simp))
  · have hi := (F.row u d s t).src.incl_on (F.row u d s t).ker
    have im := Ob.im_incl (F.row u d s t).ker_le_full
    suffices fac : ∀ X e, (Arr.On e X (HasPlus.plus (F.obj (u+d)) (F.obj (u+d)))) →
        e.im ≤ (F.row u d s t).ker → e.im ≤ (F.col u d s t).im by
      exact im.ge.trans (fac _ _ ⟨hi.src, hi.tgt.trans (F.src_row ..)⟩ im.le)
    intro X e he hi
    let a := ((F.obj (u+d)).fst (F.obj (u+d))).comp e
    let b := ((F.obj (u+d)).snd (F.obj (u+d))).comp e
    have ha : Arr.On a X (F.obj (u+d)) := ⟨he.src,rfl⟩
    have hb : Arr.On b X (F.obj (u+d)) := ⟨he.src,rfl⟩
    have hab : a.pair b = e := Arr.pair_eta he.tgt
    obtain ⟨g,hg,hg'⟩ := lift X a b ha hb ((pair_ker ha hb).mp (by rwa [hab]))
    have heq : (F.col u d s t).comp g = e := by rw [col, Arr.pair_comp (by simp), hg, hg', hab]
    rw [← heq]
    exact Arr.im_comp_le_im ..

end

/-! Reachability -/

/-- A pencil which one can step along everywhere. -/
structure Uniform (F : Pen T C) (d : HMat ℕ) (s t : T.A) : Prop
    extends T.Pencil d s t where
  step {u : HMat ℕ} : u ∈ F.dom → u+d ∈ F.dom
  lex {u : HMat ℕ} : u ∈ F.dom → LexAt F u d s t

/-- A subdomain that can be reached by chains of uniform steps,
in induction form. -/
structure Reach (F : Pen T C) (D : Set (HMat ℕ)) : Prop extends F.Act where
  sub : D ⊆ F.dom
  descend {P : HMat ℕ → Prop}
    (base : ∀ v ∈ D, P v)
    (step : ∀ v ∈ F.dom, ∀ d s t, Uniform F d s t → P (v+d) → P v) :
    ∀ v ∈ F.dom, P v

/-- A high tail. -/
def tail (F : Pen T C) (a : HMat ℕ) : Set (HMat ℕ) :=
  {v | v ∈ F.dom ∧ a ≤ v}

theorem reach_tail (hf : F.RawLex) (a : HMat ℕ) (ha : a.On F.supp) :
    Reach F (tail F a) where
  toAct := hf.toAct
  sub _ h := h.1
  descend {P} base step v hv := by
    apply axis_descent (P := fun u => u ∈ F.dom → P u) ha
      (fun u h hu => base u ⟨hu,h⟩) ?_ v (hf.width hv).on hv
    intro i hi
    obtain ⟨q,s,t,hq,p,h⟩ := hf.exists_lex hi
    have e : Uniform F _ s t := ⟨p, fun hu => hf.stepRat hu hi hq.le, h _⟩
    exact ⟨q,hq,fun u ih hu => step u hu _ _ _ e (ih (e.step hu))⟩

/-- Arrows are detected in the reached domain. -/
theorem Reach.detect [T.Laws] (h : Reach F D) (hu : u ∈ F.dom) {a b : C.Arr}
    (ha : Arr.On a X (F.obj u)) (hb : Arr.On b X (F.obj u))
    (test : ∀ v ∈ D, ∀ s ∈ T.H (v-u), (F.map u v s).comp a = (F.map u v s).comp b) :
    a = b := by
  let P := fun u => ∀ a b, (Arr.On a X (F.obj u)) → (Arr.On b X (F.obj u)) →
    (∀ v ∈ D, ∀ s ∈ T.H (v-u), (F.map u v s).comp a = (F.map u v s).comp b) → a = b
  refine h.descend (P := P) ?_ ?_ u hu a b ha hb test
  · intro u hu a b ha hb test
    have e := test u hu 1 (T.one_at u)
    rwa [h.map_one (h.sub hu), Arr.id_comp ha.tgt, Arr.id_comp hb.tgt] at e
  · intro u hu d s t p ih a b ha hb test
    have sq (r) (hr : r ∈ T.H (u+d-u)) :
        (F.map u (u+d) r).comp a = (F.map u (u+d) r).comp b := by
      refine ih _ _ ((F.map_on ..).comp ha) ((F.map_on ..).comp hb) ?_
      intro v hv g hg
      rw [← Arr.comp_assoc, ← Arr.comp_assoc, h.map_comp hu (p.step hu) (h.sub hv) hr hg]
      exact test v hv _ (T.comp_mem hg hr)
    exact col_cancel (p.lex hu) ha hb (sq s (p.left_at u)) (sq t (p.right_at u))

/-- To prove something at every width, start on the grid
(or handle empty grid), and descend by arbitrary pencils. -/
theorem descend_all [T.Laws] (hf : F.RawLex) (P : HMat ℕ → Prop)
    (empty : F.dom = ∅ → ∀ u, P u)
    (base : ∀ u ∈ F.dom, P u)
    (step : ∀ u d : HMat ℕ, ∀ s t, u.Width F.supp → d.On F.supp → d.Step →
      T.Pencil d s t → P (u+d) → P u)
    (v : HMat ℕ) (hv : v.Width F.supp) : P v := by
  rcases Set.eq_empty_or_nonempty F.dom with he | he
  · exact empty he v
  obtain ⟨w,hw,hw',h⟩ := hf.cofinal he v hv
  refine (domain_all F.supp).walk_down hv hw' h (base w hw) ?_
  intro u hu d hon hs
  obtain ⟨s,t,p⟩ := T.exists_pencil hs
  exact step u d s t hu hon hs p

end Conjectures.Bsd.TowerUnified.Pen.Proof

end

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Cone descent across uniform pencils for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat

abbrev Legs (T : Tower) (C : Sheet) := HMat ℕ → T.A → C.Arr

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {D E : Set (HMat ℕ)} {X Y : C.Ob} {u v w : HMat ℕ} {s t f g : T.A}
  {x y z : Legs T C}

/-- Cone based at object X and width u. Legs to the pencil module
values indexed by sections. -/
structure Cone (F : Pen T C) (D : Set (HMat ℕ)) (X : C.Ob) (u : HMat ℕ)
    (x : Legs T C) : Prop where
  on {v : HMat ℕ} {f : T.A} : v ∈ D → f ∈ T.H (v-u) → Arr.On (x v f) X (F.obj v)
  add {v : HMat ℕ} {f g : T.A} : v ∈ D → f ∈ T.H (v-u) → g ∈ T.H (v-u) →
    x v (f+g) = x v f + x v g
  comp {v w : HMat ℕ} {f g : T.A} : v ∈ D → w ∈ D → f ∈ T.H (v-u) → g ∈ T.H (w-v) →
    (F.map v w g).comp (x v f) = x w (g*f)

structure EqCone (D : Set (HMat ℕ)) (u : HMat ℕ) (x y : Legs T C) : Prop where
  eq {v : HMat ℕ} {f : T.A} : v ∈ D → f ∈ T.H (v-u) → x v f = y v f

theorem Cone.mono (h : Cone F D X u x) (hE : E ⊆ D) : Cone F E X u x where
  on hv := h.on (hE hv)
  add hv := h.add (hE hv)
  comp hv hw := h.comp (hE hv) (hE hw)

theorem EqCone.mono (h : EqCone D u x y) (hE : E ⊆ D) :
    EqCone E u x y := ⟨fun hv => h.eq (hE hv)⟩

theorem EqCone.refl : EqCone D u x x := ⟨fun _ _ => rfl⟩
theorem EqCone.symm (h : EqCone D u x y) : EqCone D u y x :=
  ⟨fun hv hf => (h.eq hv hf).symm⟩
theorem EqCone.trans (h : EqCone D u x y) (i : EqCone D u y z) : EqCone D u x z :=
  ⟨fun hv hf => (h.eq hv hf).trans (i.eq hv hf)⟩

def pre (x : Legs T C) (a : C.Arr) : Legs T C := fun v f => (x v f).comp a
def move (x : Legs T C) (s : T.A) : Legs T C := fun v f => x v (f*s)

theorem pre_pre (x : Legs T C) (a b : C.Arr) :
    pre (pre x a) b = pre x (a.comp b) := by
  funext v f; exact Arr.comp_assoc ..

theorem move_move (x : Legs T C) (s t : T.A) :
    move (move x s) t = move x (t*s) := by
  funext v f; simp [move, mul_assoc]

theorem move_comm (x : Legs T C) (s t : T.A) :
    move (move x s) t = move (move x t) s := by
  rw [move_move, move_move, mul_comm]

theorem move_one (x : Legs T C) : move x 1 = x := by
  funext v f; simp [move]

theorem move_pre (x : Legs T C) (a : C.Arr) (s : T.A) :
    move (pre x a) s = pre (move x s) a := rfl

theorem cone_map (hf : F.Act) (hu : u ∈ F.dom) :
    Cone F F.dom (F.obj u) u (F.map u) where
  on _ _ := F.map_on ..
  add := hf.map_add hu
  comp := hf.map_comp hu

theorem Cone.pre (h : Cone F D X u x) {a : C.Arr} (ha : Arr.On a Y X) :
    Cone F D Y u (pre x a) where
  on hv hf := ⟨ha.src,(h.on hv hf).tgt⟩
  add hv hf hg := by
    unfold Proof.pre
    rw [h.add hv hf hg, Arr.add_comp ((h.on hv hf).par (h.on hv hg))]
  comp hv hw hf hg := by
    unfold Proof.pre
    rw [← Arr.comp_assoc, h.comp hv hw hf hg]

theorem Cone.pre_id (h : Cone F D X u x) : EqCone D u (Proof.pre x X.id) x :=
  ⟨fun hv hf => Arr.comp_id (h.on hv hf).src⟩

theorem EqCone.pre (h : EqCone D u x y) (a : C.Arr) :
    EqCone D u (pre x a) (pre y a) :=
  ⟨fun hv hf => congrArg (Arr.comp · a) (h.eq hv hf)⟩

variable [T.Laws]

theorem Cone.move (h : Cone F D X u x) (hs : s ∈ T.H (v-u)) :
    Cone F D X v (move x s) where
  on hw hf := h.on hw (T.comp_mem hf hs)
  add hw hf hg := by
    unfold Proof.move
    rw [add_mul]
    exact h.add hw (T.comp_mem hf hs) (T.comp_mem hg hs)
  comp hw hw' hf hg := by
    unfold Proof.move
    rw [h.comp hw hw' (T.comp_mem hf hs) hg, mul_assoc]

theorem EqCone.move (h : EqCone D u x y) (hs : s ∈ T.H (v-u)) :
    EqCone D v (move x s) (move y s) :=
  ⟨fun hv hf => h.eq hv (T.comp_mem hf hs)⟩

theorem Cone.one (h : Cone F D X u x) (hu : u ∈ D) (hv : v ∈ D) (hf : f ∈ T.H (v-u)) :
    (F.map u v f).comp (x u 1) = x v f := by
  rw [h.comp hu hv (T.one_at u) hf, mul_one]

/-! Descent -/

theorem Reach.eq (h : Reach F D) (hx : Cone F F.dom X u x) (hy : Cone F F.dom X u y)
    (he : EqCone D u x y) : EqCone F.dom u x y where
  eq hv hf := by
    refine h.detect hv (hx.on hv hf) (hy.on hv hf) ?_
    intro w hw g hg
    rw [hx.comp hv (h.sub hw) hf hg, hy.comp hv (h.sub hw) hf hg]
    exact he.eq hw (T.comp_mem hg hf)

/-- A leg compatible with projection to D, as needed for extending x. -/
structure Projects (F : Pen T C) (D : Set (HMat ℕ)) (X : C.Ob) (x : Legs T C)
    (v : HMat ℕ) (f : T.A) (a : C.Arr) : Prop where
  on : Arr.On a X (F.obj v)
  comp {w : HMat ℕ} {g : T.A} : w ∈ D → g ∈ T.H (w-v) → (F.map v w g).comp a = x w (g*f)

variable {a b : C.Arr}

omit [T.Laws] in
theorem Cone.projects (hx : Cone F D X u x) (hv : v ∈ D) (hf : f ∈ T.H (v-u)) :
    Projects F D X x v f (x v f) :=
  ⟨hx.on hv hf, fun hw => hx.comp hv hw hf⟩

theorem Projects.unique (ha : Projects F D X x v f a) (hb : Projects F D X x v f b)
    (h : Reach F D) (hv : v ∈ F.dom) : a = b :=
  h.detect hv ha.on hb.on (fun _ hw _ hg => (ha.comp hw hg).trans (hb.comp hw hg).symm)

theorem Projects.map (ha : Projects F D X x v f a)
    (h : Reach F D) (hv : v ∈ F.dom) (hw : w ∈ F.dom) (hg : g ∈ T.H (w-v)) :
    Projects F D X x w (g*f) ((F.map v w g).comp a) where
  on := ⟨ha.on.src,F.tgt_map ..⟩
  comp hw' hg' := by
    rw [← Arr.comp_assoc, h.map_comp hv hw (h.sub hw') hg hg',
      ha.comp hw' (T.comp_mem hg' hg), mul_assoc]

theorem Projects.add (ha : Projects F D X x v f a) (hb : Projects F D X x v g b)
    (hx : Cone F D X u x) (hf : f ∈ T.H (v-u)) (hg : g ∈ T.H (v-u)) :
    Projects F D X x v (f+g) (a+b) where
  on := ⟨ha.on.src,ha.on.tgt⟩
  comp hw hr := by
    rw [Arr.comp_add _ (ha.on.par hb.on), ha.comp hw hr, hb.comp hw hr, mul_add,
      hx.add hw (T.comp_mem hr hf) (T.comp_mem hr hg)]

/-- Descend one projecting leg through a pencil. -/
theorem Reach.step (h : Reach F D) (hx : Cone F D X u x)
    {d : HMat ℕ} (p : Uniform F d s t)
    (hv : v ∈ F.dom) (hf : f ∈ T.H (v-u))
    (ha : Projects F D X x (v+d) (s*f) a)
    (hb : Projects F D X x (v+d) (t*f) b) :
    ∃ c, Projects F D X x v f c := by
  have hv₁ := p.step hv
  have hv₂ := p.step hv₁
  have pa := ha.map h hv₁ hv₂ (p.right_at _)
  have pb := hb.map h hv₁ hv₂ (p.left_at _)
  rw [mul_left_comm] at pa
  obtain ⟨c,hc,rfl,rfl⟩ := col_lift (p.lex hv) ha.on hb.on (pa.unique pb h hv₂)
  refine ⟨c,hc,?_⟩
  intro w g hw hg
  have hw₀ := h.sub hw
  have hw₁ := p.step hw₀
  have pj := hx.projects hw (T.comp_mem hg hf)
  have sq (r) (hr : r ∈ T.H d)
      (pr : Projects F D X x (v+d) (r*f) ((F.map v (v+d) r).comp c)) :
      (F.map w (w+d) r).comp ((F.map v w g).comp c) =
      (F.map w (w+d) r).comp (x w (g*f)) := by
    have hr₀ : r ∈ T.H (v+d-v) := by simpa using hr
    have hg₁ : g ∈ T.H (w+d-(v+d)) := by simpa using hg
    have hr₁ : r ∈ T.H (w+d-w) := by simpa using hr
    rw [← Arr.comp_assoc, h.map_square hv hw₀ hv₁ hw₁ hg hr₀ (by simp), Arr.comp_assoc]
    have pp := pr.map h hv₁ hw₁ hg₁
    rw [mul_left_comm] at pp
    exact pp.unique (pj.map h hw₀ hw₁ hr₁) h hw₁
  exact col_cancel (p.lex hw₀) ((F.map_on ..).comp hc) pj.on (sq s p.left ha) (sq t p.right hb)

theorem Reach.extend (h : Reach F D) (hx : Cone F D X u x) :
    ∃ y, Cone F F.dom X u y ∧ EqCone D u y x := by
  have legs : ∀ v ∈ F.dom, ∀ f ∈ T.H (v-u), ∃ a, Projects F D X x v f a := by
    refine h.descend (fun _ hv _ hf => ⟨_, hx.projects hv hf⟩) ?_
    intro v hv d s t p ih f hf
    obtain ⟨a,ha⟩ := ih _ (T.comp_mem (p.left_at v) hf)
    obtain ⟨b,hb⟩ := ih _ (T.comp_mem (p.right_at v) hf)
    exact h.step hx p hv hf ha hb
  let : Nonempty C.Arr := ⟨X.id⟩
  choose! y hy using legs
  refine ⟨y,⟨?_,?_,?_⟩,⟨?_⟩⟩
  · exact fun hv hf => (hy _ hv _ hf).on
  · intro v f g hv hf hg
    exact (hy _ hv _ (Submodule.add_mem _ hf hg)).unique
      ((hy _ hv _ hf).add (hy _ hv _ hg) hx hf hg) h hv
  · intro v w f g hv hw hf hg
    exact ((hy _ hv _ hf).map h hv hw hg).unique (hy _ hw _ (T.comp_mem hg hf)) h hw
  · intro v f hv hf
    exact (hy _ (h.sub hv) _ hf).unique (hx.projects hv hf) h (h.sub hv)

end Conjectures.Bsd.TowerUnified.Pen.Proof

end

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Pencil exactness on cones and equalizers for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat

variable {T : Tower} {C : Sheet} {F : Pen T C}
  {D : Set (HMat ℕ)} {X : C.Ob} {u v d : HMat ℕ}
  {s t a b a' b' : T.A} {x y z : Legs T C}

/-- Lex pencil rule on cones. -/
structure Koszul (F : Pen T C) (D : Set (HMat ℕ))
    (u d : HMat ℕ) (s t : T.A) : Prop extends T.Pencil d s t where
  cancel {X : C.Ob} {x y : Legs T C} :
    Cone F D X u x → Cone F D X u y →
    EqCone D (u+d) (move x s) (move y s) →
    EqCone D (u+d) (move x t) (move y t) →
    EqCone D u x y
  lift {X : C.Ob} {x y : Legs T C} :
    Cone F D X (u+d) x → Cone F D X (u+d) y →
    EqCone D (u+d+d) (move x t) (move y s) →
    ∃ z, Cone F D X u z ∧ EqCone D (u+d) (move z s) x ∧ EqCone D (u+d) (move z t) y

theorem Cone.zero_apply (hx : Cone F D X u x) (hv : v ∈ D) (e : C.El) :
    x v 0 e = 0 := by
  have h0 := Submodule.zero_mem (T.H (v-u))
  have ha := hx.add hv h0 h0
  rw [add_zero] at ha
  have h := Arr.congr_apply ha e
  rw [Arr.add_apply ((hx.on hv h0).par (hx.on hv h0))] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable [T.Laws]

/-- Two decompositions differ by a Koszul relation. -/
theorem change_split (p : T.Pencil d s t)
    (ha : a ∈ T.H (v-(u+d))) (hb : b ∈ T.H (v-(u+d)))
    (ha' : a' ∈ T.H (v-(u+d))) (hb' : b' ∈ T.H (v-(u+d)))
    (e : a*s+b*t = a'*s+b'*t) :
    ∃ k ∈ T.H (v-(u+d+d)), a = a'+k*t ∧ b' = k*s+b := by
  have eq : s*(a-a') = t*(b'-b) := by
    rw [mul_comm s, mul_comm t, sub_mul, sub_mul, sub_eq_sub_iff_add_eq_add]
    rwa [add_comm (b'*t)]
  obtain ⟨k,hk,r₁,r₂⟩ := T.pencil_kernel p
    (Submodule.sub_mem _ hb' hb) (Submodule.sub_mem _ ha ha') eq
  rw [← sub_sub]
  rw [mul_comm t] at r₂
  rw [mul_comm s] at r₁
  exact ⟨k,hk,sub_eq_iff_eq_add'.mp r₂,sub_eq_iff_eq_add.mp r₁⟩

theorem eval_split (p : T.Pencil d s t)
    (hx : Cone F D X (u+d) x) (hy : Cone F D X (u+d) y)
    (he : EqCone D (u+d+d) (move x t) (move y s))
    (hv : v ∈ D)
    (ha : a ∈ T.H (v-(u+d))) (hb : b ∈ T.H (v-(u+d)))
    (ha' : a' ∈ T.H (v-(u+d))) (hb' : b' ∈ T.H (v-(u+d)))
    (e : a*s+b*t = a'*s+b'*t) :
    x v a + y v b = x v a' + y v b' := by
  obtain ⟨k,hk,rfl,rfl⟩ := change_split p ha hb ha' hb' e
  have eq : x v (k*t) = y v (k*s) := he.eq hv hk
  have hkt := T.comp_mem hk (p.right_at (u+d))
  have hks := T.comp_mem hk (p.left_at (u+d))
  rw [hx.add hv ha' hkt, hy.add hv hks hb, eq]
  have ha₁ := hx.on hv ha'
  have hb₁ := hy.on hv hks
  have hc₁ := hy.on hv hb
  refine Arr.ext rfl rfl (fun z => ?_)
  rw [Arr.add_apply (f := x v a' + y v (k*s)) (g := y v b) ⟨(ha₁.par hc₁).1, (ha₁.par hc₁).2⟩,
    Arr.add_apply (f := x v a') (g := y v (k*s) + y v b) ⟨(ha₁.par hb₁).1, (ha₁.par hb₁).2⟩,
    Arr.add_apply (ha₁.par hb₁), Arr.add_apply (hb₁.par hc₁), add_assoc]

/-- If the whole domain is high enough, prove pencil rule directly. -/
theorem koszul_high (p : T.Pencil d s t) (hs : d.Step)
    (high : ∀ v ∈ D, u+d+d+d ≤ v) :
    Koszul F D u d s t where
  toPencil := p
  cancel {X x y} hx hy es et := by
    refine ⟨?_⟩
    intro v f hv hf
    obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
    have ha' := T.comp_mem ha (p.left_at u)
    have hb' := T.comp_mem hb (p.right_at u)
    rw [hx.add hv ha' hb', hy.add hv ha' hb']
    exact congrArg₂ (· + ·) (es.eq hv ha) (et.eq hv hb)
  lift {X x y} hx hy he := by
    have ex : ∀ v ∈ D, ∀ f ∈ T.H (v-u),
        ∃ c, (Arr.On c X (F.obj v)) ∧
        ∀ a ∈ T.H (v-(u+d)), ∀ b ∈ T.H (v-(u+d)), f = a*s+b*t → c = x v a + y v b := by
      intro v hv f hf
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      exact ⟨x v a + y v b,⟨(hx.on hv ha).src,(hx.on hv ha).tgt⟩,fun _ ha' _ hb' =>
        eval_split p hx hy he hv ha hb ha' hb'⟩
    let : Nonempty C.Arr := ⟨X.id⟩
    choose! z hz hz' using ex
    refine ⟨z,⟨fun hv hf => hz _ hv _ hf, ?_, ?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro v f g hv hf hg
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      obtain ⟨a',ha',b',hb',rfl⟩ := high_lift p hs (high v hv) hg
      rw [hz' _ hv _ hf _ ha _ hb rfl, hz' _ hv _ hg _ ha' _ hb' rfl,
        hz' _ hv _ (Submodule.add_mem _ hf hg)
          _ (Submodule.add_mem _ ha ha') _ (Submodule.add_mem _ hb hb')
          (by rw [add_mul, add_mul, add_add_add_comm]),
        hx.add hv ha ha', hy.add hv hb hb']
      have h₁ := hx.on hv ha
      have h₂ := hx.on hv ha'
      have h₃ := hy.on hv hb
      have h₄ := hy.on hv hb'
      refine Arr.ext rfl rfl (fun e => ?_)
      rw [Arr.add_apply (f := x v a + x v a') (g := y v b + y v b') ⟨(h₁.par h₃).1, (h₁.par h₃).2⟩,
        Arr.add_apply (f := x v a + y v b) (g := x v a' + y v b') ⟨(h₁.par h₂).1, (h₁.par h₂).2⟩,
        Arr.add_apply (h₁.par h₂), Arr.add_apply (h₃.par h₄),
        Arr.add_apply (h₁.par h₃), Arr.add_apply (h₂.par h₄), add_add_add_comm]
    · intro v w f g hv hw hf hg
      obtain ⟨a,ha,b,hb,rfl⟩ := high_lift p hs (high v hv) hf
      rw [hz' _ hv _ hf _ ha _ hb rfl, Arr.comp_add _ ((hx.on hv ha).par (hy.on hv hb)),
        hx.comp hv hw ha hg, hy.comp hv hw hb hg,
        hz' _ hw _ (T.comp_mem hg hf) _ (T.comp_mem hg ha) _ (T.comp_mem hg hb)
          (by rw [mul_add, mul_assoc, mul_assoc])]
    · intro v a hv ha
      have h0 := Submodule.zero_mem (T.H (v-(u+d)))
      rw [move, hz' _ hv _ (T.comp_mem ha (p.left_at u)) _ ha _ h0 (by simp)]
      refine Arr.ext rfl rfl (fun e => ?_)
      rw [Arr.add_apply ((hx.on hv ha).par (hy.on hv h0)), hy.zero_apply hv, add_zero]
    · intro v b hv hb
      have h0 := Submodule.zero_mem (T.H (v-(u+d)))
      rw [move, hz' _ hv _ (T.comp_mem hb (p.right_at u)) _ h0 _ hb (by simp)]
      refine Arr.ext ((hx.on hv h0).src.trans (hy.on hv hb).src.symm)
        ((hx.on hv h0).tgt.trans (hy.on hv hb).tgt.symm) (fun e => ?_)
      rw [Arr.add_apply ((hx.on hv h0).par (hy.on hv hb)), hx.zero_apply hv, zero_add]

theorem Reach.koszul (h : Reach F D) (k : Koszul F D u d s t) :
    Koszul F F.dom u d s t where
  toPencil := k.toPencil
  cancel hx hy es et := h.eq hx hy (k.cancel (hx.mono h.sub) (hy.mono h.sub)
    (es.mono h.sub) (et.mono h.sub))
  lift hx hy he := by
    obtain ⟨z,hz,es,et⟩ := k.lift (hx.mono h.sub) (hy.mono h.sub) (he.mono h.sub)
    obtain ⟨w,hw,ew⟩ := h.extend hz
    have hs := k.left_at u
    have ht := k.right_at u
    exact ⟨w,hw,
      h.eq (hw.move hs) hx ((ew.move hs).trans es),
      h.eq (hw.move ht) hy ((ew.move ht).trans et)⟩

theorem koszul (hf : F.RawLex) (hu : u.Width F.supp)
    (hon : d.On F.supp) (hs : d.Step) (p : T.Pencil d s t) :
    Koszul F F.dom u d s t :=
  (reach_tail hf (u+d+d+d) (((hu.on.add hon).add hon).add hon)).koszul
    (koszul_high p hs (fun _ hv => hv.2))

/-! Cone equalizers

Although cones have infinitely many legs, equality between two cones
is tested by a single cut on the source. -/

omit [T.Laws] in
theorem diff_kernel {Y Z : C.Ob} {f g h : C.Arr}
    (hf : Arr.On f X Y) (hg : Arr.On g X Y) (hh : Arr.On h Z X) :
    f.comp h = g.comp h ↔ h.im ≤ (f-g).ker := by
  constructor
  · intro e y hy
    obtain ⟨x,-,rfl⟩ := Arr.mem_im.mp hy
    refine Arr.mem_ker.mpr ⟨by rw [Arr.src_sub, hf.src]; exact hh.apply_mem x,?_⟩
    rw [Arr.sub_apply (hf.par hg), sub_eq_zero]
    exact Arr.congr_apply e x
  · intro e
    refine Arr.ext rfl (hf.tgt.trans hg.tgt.symm) (fun x => ?_)
    have hx := (Arr.mem_ker.mp (e (h.apply_mem_im x))).2
    rw [Arr.sub_apply (hf.par hg), sub_eq_zero] at hx
    exact hx

theorem eqCone_of_one (hx : Cone F D X u x) (hy : Cone F D X u y) (hu : u ∈ D) :
    EqCone D u x y ↔ x u 1 = y u 1 := by
  refine ⟨fun h => h.eq hu (T.one_at u), fun h => ⟨?_⟩⟩
  intro v f hv hf
  rw [← hx.one hu hv hf, ← hy.one hu hv hf, h]

def HasTest (F : Pen T C) (u : HMat ℕ) : Prop :=
  ∀ X x y, Cone F F.dom X u x → Cone F F.dom X u y →
    ∃ U : C.Cut, U ≤ X.full ∧ ∀ Z f, (Arr.On f Z X) →
      (EqCone F.dom u (pre x f) (pre y f) ↔ f.im ≤ U)

theorem Koszul.hasTest (k : Koszul F F.dom u d s t) (ih : HasTest F (u+d)) :
    HasTest F u := by
  intro X x y hx hy
  have hs := k.left_at u
  have ht := k.right_at u
  obtain ⟨U,hU,h⟩ := ih X _ _ (hx.move hs) (hy.move hs)
  obtain ⟨V,-,i⟩ := ih X _ _ (hx.move ht) (hy.move ht)
  refine ⟨U ⊓ V, inf_le_left.trans hU, fun Z f hf => ?_⟩
  rw [le_inf_iff, ← h Z f hf, ← i Z f hf]
  exact ⟨fun e => ⟨e.move hs, e.move ht⟩,
    fun e => k.cancel (hx.pre hf) (hy.pre hf) e.1 e.2⟩

theorem hasTest (hf : F.RawLex) (hu : u.Width F.supp) : HasTest F u := by
  refine descend_all hf (HasTest F) ?_ ?_ ?_ u hu
  · intro he u X x y _ _
    refine ⟨X.full, le_rfl, fun Z f hf => ⟨fun _ => by rw [← hf.tgt]; exact f.im_le_full, fun _ => ⟨?_⟩⟩⟩
    intro v _ hv
    rw [he] at hv
    exact hv.elim
  · intro u hu X x y hx hy
    have hx' := hx.on hu (T.one_at u)
    have hy' := hy.on hu (T.one_at u)
    exact ⟨(x u 1 - y u 1).ker, by simpa only [Arr.src_sub, hx'.src] using (x u 1 - y u 1).ker_le_full, fun Z f hf =>
      (eqCone_of_one (hx.pre hf) (hy.pre hf) hu).trans (diff_kernel hx' hy' hf)⟩
  · intro _ _ _ _ hu hon hs p
    exact (koszul hf hu hon hs p).hasTest

omit [T.Laws] in
theorem HasTest.equalizer [C.Reg] (h : HasTest F u)
    (hx : Cone F F.dom X u x) (hy : Cone F F.dom X u y) :
    ∃ Z i, (Arr.On i Z X) ∧ i.Mono ∧ EqCone F.dom u (pre x i) (pre y i) ∧
      ∀ A f, (Arr.On f A X) → EqCone F.dom u (pre x f) (pre y f) →
        ∃ g, (Arr.On g A Z) ∧ i.comp g = f := by
  obtain ⟨U,hU,eq⟩ := h X x y hx hy
  have hi := X.incl_on U
  have hm := X.mono_incl U
  have he := Ob.im_incl hU
  refine ⟨_,_,hi,hm,(eq _ _ hi).mpr he.le,?_⟩
  intro A f hf ef
  obtain ⟨g,hg,e⟩ := (Arr.exists_comp_eq_iff hm (hf.tgt.trans hi.tgt.symm)).mpr (((eq A f hf).mp ef).trans he.ge)
  exact ⟨g,⟨hg.src.trans hf.src,hg.tgt.trans hi.src⟩,e⟩

end Conjectures.Bsd.TowerUnified.Pen.Proof

end

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Realizing cones by kernels and extending the action for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat

variable {T : Tower} {C : Sheet}

/-- A cone representing all cones at u. -/
structure Rep (F : Pen T C) (u : HMat ℕ) (X : C.Ob) (x : Legs T C) : Prop
    extends Cone F F.dom X u x where
  inject {A a b} : (Arr.On a A X) → (Arr.On b A X) → EqCone F.dom u (pre x a) (pre x b) →
    a = b
  factor {A z} : Cone F F.dom A u z → ∃ a, (Arr.On a A X) ∧ EqCone F.dom u (pre x a) z

def Representable (F : Pen T C) (u : HMat ℕ) : Prop := ∃ X x, Rep F u X x

variable [T.Laws] {F : Pen T C}
  {X : C.Ob} {u v w d : HMat ℕ} {s t : T.A} {x : Legs T C}

theorem rep_map (hf : F.Act) (hu : u ∈ F.dom) :
    Rep F u (F.obj u) (F.map u) where
  toCone := cone_map hf hu
  inject ha hb he := by
    have e := he.eq hu (T.one_at u)
    rwa [pre, pre, hf.map_one hu, Arr.id_comp ha.tgt, Arr.id_comp hb.tgt] at e
  factor hz := ⟨_,hz.on hu (T.one_at u),⟨fun hv => hz.one hu hv⟩⟩

omit [T.Laws] in
theorem representable_empty (h : F.dom = ∅) : Representable F u := by
  have emp {v} (hv : v ∈ F.dom) : False := by simp [h] at hv
  refine ⟨0,F.map u,⟨fun hv => (emp hv).elim, fun hv => (emp hv).elim,
      fun hv => (emp hv).elim⟩,?_,?_⟩
  · intro A a b ha hb _
    refine Arr.ext (ha.src.trans hb.src.symm) (ha.tgt.trans hb.tgt.symm) (fun e => ?_)
    have ha' : a e = 0 := by simpa only [Ob.full_zero, Cut.mem_bot, ha.tgt] using a.apply_mem e
    have hb' : b e = 0 := by simpa only [Ob.full_zero, Cut.mem_bot, hb.tgt] using b.apply_mem e
    exact ha'.trans hb'.symm
  · intro A z _
    exact ⟨A.zero 0,⟨rfl,rfl⟩,⟨fun hv => (emp hv).elim⟩⟩

/-- The representation descends one step using pencil Lex and an equalizer. -/
theorem Koszul.representable [C.Reg] (k : Koszul F F.dom u d s t)
    (test : HasTest F (u+d+d)) (above : Representable F (u+d)) : Representable F u := by
  obtain ⟨X,x,hx⟩ := above
  have hs := k.left_at u
  have ht := k.right_at u
  have hs' := k.left_at (u+d)
  have ht' := k.right_at (u+d)
  have h₁ := hx.toCone.pre (Y := HasPlus.plus X X) (a := X.fst X) ⟨rfl,rfl⟩
  have h₂ := hx.toCone.pre (Y := HasPlus.plus X X) (a := X.snd X) ⟨rfl,rfl⟩
  obtain ⟨Y,i,hi,hm,he,univ⟩ := test.equalizer (h₁.move ht') (h₂.move hs')
  obtain ⟨y,hy,es,et⟩ := k.lift (h₁.pre hi) (h₂.pre hi) he
  -- Coordinates of a map into Y are read off from the two moved cones.
  have first (a) :
      EqCone F.dom (u+d) (move (pre y a) s) (pre x ((X.fst X).comp (i.comp a))) := by
    rw [move_pre, ← pre_pre, ← pre_pre]
    exact es.pre a
  have second (a) :
      EqCone F.dom (u+d) (move (pre y a) t) (pre x ((X.snd X).comp (i.comp a))) := by
    rw [move_pre, ← pre_pre, ← pre_pre]
    exact et.pre a
  refine ⟨Y,y,hy,?_,?_⟩
  · intro A a b ha hb e
    have c₁ := hx.inject (A := A) (a := (X.fst X).comp (i.comp a)) (b := (X.fst X).comp (i.comp b)) ⟨ha.src,rfl⟩ ⟨hb.src,rfl⟩
      ((first a).symm.trans ((e.move hs).trans (first b)))
    have c₂ := hx.inject (A := A) (a := (X.snd X).comp (i.comp a)) (b := (X.snd X).comp (i.comp b)) ⟨ha.src,rfl⟩ ⟨hb.src,rfl⟩
      ((second a).symm.trans ((e.move ht).trans (second b)))
    have hpair := congrArg₂ Arr.pair c₁ c₂
    rw [Arr.pair_eta (f := i.comp a) hi.tgt, Arr.pair_eta (f := i.comp b) hi.tgt] at hpair
    exact hm.cancel (ha.tgt.trans hi.src.symm) (hb.tgt.trans hi.src.symm) hpair
  · intro A z hz
    obtain ⟨a,ha,ea⟩ := hx.factor (hz.move hs)
    obtain ⟨b,hb,eb⟩ := hx.factor (hz.move ht)
    have fst : (X.fst X).comp (a.pair b) = a := by
      simpa only [ha.tgt, hb.tgt] using Arr.fst_comp_pair a b
    have snd : (X.snd X).comp (a.pair b) = b := by
      simpa only [ha.tgt, hb.tgt] using Arr.snd_comp_pair rfl rfl (ha.src.trans hb.src.symm)
    have hab : Arr.On (a.pair b) A (HasPlus.plus X X) :=
      ⟨ha.src,by rw [Arr.tgt_pair, ha.tgt, hb.tgt]; rfl⟩
    obtain ⟨c,hc,e⟩ := univ A (a.pair b) hab (by
      rw [← move_pre, ← move_pre _ _ s, pre_pre, pre_pre,
        fst, snd]
      apply (ea.move ht').trans
      rw [move_comm z]
      exact (eb.move hs').symm)
    refine ⟨c,hc,k.cancel (hy.pre hc) hz ((first c).trans ?_) ((second c).trans ?_)⟩
    · rw [e, fst]
      exact ea
    · rw [e, snd]
      exact eb

theorem representable [C.Reg] (hf : F.RawLex) (hu : u.Width F.supp) :
    Representable F u :=
  descend_all hf (Representable F)
    (fun he _ => representable_empty he)
    (fun _ hu => ⟨_,_,rep_map hf.toAct hu⟩)
    (fun _ _ _ _ hu hon hs p => (koszul hf hu hon hs p).representable
      (hasTest hf ((hu.add (hs.width hon)).add (hs.width hon)))) u hu

/-! Assembly of the completion -/

/-- A system of representatives with induced arrows. -/
structure Realization (F G : Pen T C) (r : HMat ℕ → Legs T C) : Prop where
  supp : G.supp = F.supp
  dom : G.dom = all F.supp
  rep {u : HMat ℕ} : u ∈ G.dom → Rep F u (G.obj u) (r u)
  induce {u v : HMat ℕ} {s : T.A} : u ∈ G.dom → v ∈ G.dom → s ∈ T.H (v-u) →
    EqCone F.dom v (pre (r v) (G.map u v s)) (move (r u) s)

theorem exists_realization [C.Reg] (hf : F.RawLex) :
    ∃ G r, Realization F G r ∧ G.EqOn F F.dom := by
  have ex : ∀ u ∈ all F.supp, ∃ X x, Rep F u X x ∧
      (u ∈ F.dom → X = F.obj u ∧ x = F.map u) := by
    intro u hu
    by_cases h : u ∈ F.dom
    · exact ⟨_,_,rep_map hf.toAct h,fun _ => ⟨rfl,rfl⟩⟩
    · obtain ⟨X,x,hx⟩ := representable hf hu
      exact ⟨X,x,hx,fun hu => (h hu).elim⟩
  let : Nonempty C.Ob := ⟨0⟩
  let : Nonempty (Legs T C) := ⟨F.map 0⟩
  choose! Y r rep base using ex
  have arrows : ∀ u v s, ∃ f, (Arr.On f (Y u) (Y v)) ∧
      (u ∈ all F.supp → v ∈ all F.supp → s ∈ T.H (v-u) →
        EqCone F.dom v (pre (r v) f) (move (r u) s)) := by
    intro u v s
    by_cases h : u ∈ all F.supp ∧ v ∈ all F.supp ∧ s ∈ T.H (v-u)
    · obtain ⟨hu,hv,hs⟩ := h
      obtain ⟨f,hf,e⟩ := (rep v hv).factor ((rep u hu).toCone.move hs)
      exact ⟨f,hf,fun _ _ _ => e⟩
    · exact ⟨(Y u).zero (Y v), ⟨rfl,rfl⟩, fun hu hv hs => (h ⟨hu,hv,hs⟩).elim⟩
  choose m on ind using arrows
  refine ⟨⟨F.supp, all F.supp, Y, m, on⟩, r,
    ⟨rfl,rfl,rep _,ind _ _ _⟩,
    fun hu => (base _ (hf.width hu) hu).1, ?_⟩
  intro u v s hu hv hs
  change m u v s = _
  obtain ⟨-,eu⟩ := base _ (hf.width hu) hu
  obtain ⟨ev,ev'⟩ := base _ (hf.width hv) hv
  have eq := (ind _ _ _ (hf.width hu) (hf.width hv) hs).eq hv (T.one_at v)
  rwa [eu, ev', pre, move, one_mul, hf.map_one hv, Arr.id_comp ((on ..).tgt.trans ev)] at eq

namespace Realization

variable {G : Pen T C} {r : HMat ℕ → Legs T C}

omit [T.Laws] in
theorem comp (h : Realization F G r) (hu : u ∈ G.dom) (hv : v ∈ G.dom)
    (hs : s ∈ T.H (v-u)) (a : C.Arr) :
    EqCone F.dom v (pre (r v) ((G.map u v s).comp a)) (move (pre (r u) a) s) := by
  rw [← pre_pre]
  exact (h.induce hu hv hs).pre a

omit [T.Laws] in
theorem domain (h : Realization F G r) : Domain G.supp G.dom := by
  rw [h.supp, h.dom]; exact domain_all _

theorem act (h : Realization F G r) : G.Act where
  width := h.domain.width
  map_one {u} hu := by
    apply (h.rep hu).inject (G.map_on ..) ⟨rfl,rfl⟩
    apply (h.induce hu hu (T.one_at u)).trans
    rw [move_one]
    exact (h.rep hu).toCone.pre_id.symm
  map_add {u v s t} hu hv hs ht := by
    apply (h.rep hv).inject (b := G.map u v s + G.map u v t) (G.map_on ..) ⟨G.src_map u v s,G.tgt_map u v s⟩
    apply (h.induce hu hv (Submodule.add_mem _ hs ht)).trans
    refine ⟨?_⟩
    intro w f hw hf
    rw [move, pre, mul_add, Arr.comp_add _ ((G.map_on ..).par (G.map_on ..))]
    exact ((h.rep hu).add hw (T.comp_mem hf hs) (T.comp_mem hf ht)).trans
      (congrArg₂ (· + ·) ((h.induce hu hv hs).symm.eq hw hf) ((h.induce hu hv ht).symm.eq hw hf))
  map_comp hu hv hw hs ht := by
    apply (h.rep hw).inject ((G.map_on ..).comp (G.map_on ..)) (G.map_on ..)
    apply (h.comp hv hw ht _).trans
    apply ((h.induce hu hv hs).move ht).trans
    rw [move_move]
    exact (h.induce hu hw (T.comp_mem ht hs)).symm

theorem lex [C.Reg] (h : Realization F G r) (hf : F.RawLex) : Lex G where
  toDomain := h.domain
  map_one := h.act.map_one
  map_add := h.act.map_add
  map_comp := h.act.map_comp
  lexAt {u d s t} hu hon hs p := by
    have hv := h.domain.add_step hu hon hs
    have hw := h.domain.add_step hv hon hs
    rw [h.supp] at hon
    have k := koszul hf (show u ∈ all F.supp from h.dom ▸ hu) hon hs p
    refine test_lex h.act hu hv hw p ?_ ?_
    · intro X a b ha hb es et
      apply (h.rep hu).inject ha hb
      apply k.cancel ((h.rep hu).toCone.pre ha) ((h.rep hu).toCone.pre hb)
      · apply (h.comp hu hv (p.left_at u) a).symm.trans
        rw [es]
        exact h.comp hu hv (p.left_at u) b
      · apply (h.comp hu hv (p.right_at u) a).symm.trans
        rw [et]
        exact h.comp hu hv (p.right_at u) b
    · intro X a b ha hb he
      obtain ⟨z,hz,es,et⟩ := k.lift
        ((h.rep hv).toCone.pre ha) ((h.rep hv).toCone.pre hb) (by
          apply (h.comp hv hw (p.right_at _) a).symm.trans
          rw [he]
          exact h.comp hv hw (p.left_at _) b)
      obtain ⟨g,hg,e⟩ := (h.rep hu).factor hz
      refine ⟨g,(h.rep hv).inject ((G.map_on ..).comp hg) ha ?_,(h.rep hv).inject ((G.map_on ..).comp hg) hb ?_⟩
      · exact (h.comp hu hv (p.left_at u) g).trans ((e.move (p.left_at u)).trans es)
      · exact (h.comp hu hv (p.right_at u) g).trans ((e.move (p.right_at u)).trans et)

end Realization

theorem extension_lex [C.Reg] (hf : F.RawLex) :
    ∃ G : Pen T C, G.supp = F.supp ∧ G.dom = all F.supp ∧ G.EqOn F F.dom ∧ Lex G := by
  obtain ⟨G,_,h,e⟩ := exists_realization hf
  exact ⟨G,h.supp,h.dom,e,h.lex hf⟩

end Conjectures.Bsd.TowerUnified.Pen.Proof

end

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Total section module and exact extension for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen

variable {T : Tower} {C : Sheet} {F G : Pen T C} {D : Set (HMat ℕ)}

theorem Act.overDom (h : F.Act) (hs : D ⊆ F.dom) : (F.overDom D).Act where
  width hu := h.width (hs hu)
  map_one hu := h.map_one (hs hu)
  map_add hu hv := h.map_add (hs hu) (hs hv)
  map_comp hu hv hw := h.map_comp (hs hu) (hs hv) (hs hw)

theorem Act.map_comp_apply (h : F.Act) {u v w s t}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hw : w ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (w-v)) (x : C.El) :
    F.map v w t (F.map u v s x) = F.map u w (t*s) x :=
  Arr.congr_apply (h.map_comp hu hv hw hs ht) x

namespace EqOn
variable {u d : HMat ℕ} {s t : T.A}
theorem col (h : F.EqOn G D) (hu : u ∈ D) (hv : u+d ∈ D) (hp : T.Pencil d s t) :
    F.col u d s t = G.col u d s t := by
  rw [Pen.col, Pen.col, h.map hu hv (hp.left_at _), h.map hu hv (hp.right_at _)]

theorem row (h : F.EqOn G D) (hv : u+d ∈ D) (hw : u+d+d ∈ D) (hp : T.Pencil d s t) :
    F.row u d s t = G.row u d s t := by
  rw [Pen.row, Pen.row, h.map hv hw (hp.left_at _), h.map hv hw (hp.right_at _)]

end EqOn

theorem restrictLex (h : Lex F) (hs : D ⊆ F.dom) (hd : Domain F.supp D) :
    Lex (F.overDom D) :=
  { hd, h.toAct.overDom hs with lexAt := fun hu h₁ h₂ hp =>
      ⟨(h.lexAt (hs hu) h₁ h₂ hp).mono, (h.lexAt (hs hu) h₁ h₂ hp).exact⟩ }

end Conjectures.Bsd.TowerUnified.Pen

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat

variable {T : Tower} {C : Sheet} {F : Pen T C}

class Full (F : Pen T C) : Prop where
  lex : Lex F
  mem {u : HMat ℕ} : u.Width F.supp → u ∈ F.dom

def total (F : Pen T C) : AddSubgroup (HMat ℕ → C.El) where
  toAddSubsemigroup :=
    ⟨{x | ∀ u, x u ∈ (F.obj u).full ∧ (¬ u.Width F.supp → x u = 0)},
     fun hx hy u => ⟨Cut.add_mem _ (hx u).1 (hy u).1, fun hu => by
       rw [Pi.add_apply, (hx u).2 hu, (hy u).2 hu, add_zero]⟩⟩
  zero_mem' u := ⟨Cut.zero_mem _,fun _ => rfl⟩
  neg_mem' hx u := ⟨Cut.neg_mem _ (hx u).1,fun hu => by rw [Pi.neg_apply, (hx u).2 hu, neg_zero]⟩

def Total (F : Pen T C) := ↥(total F)

namespace Total

instance : AddCommGroup (Total F) := inferInstanceAs (AddCommGroup ↥(total F))
def val (x : Total F) : HMat ℕ → C.El := x.1
instance : CoeFun (Total F) (fun _ => HMat ℕ → C.El) := ⟨val⟩

variable {x y : Total F} {u v d : HMat ℕ} {s t : Op T F.supp}

theorem mem (x : Total F) (u) : x u ∈ (F.obj u).full := (x.2 u).1
theorem outside (x : Total F) (h : ¬ u.Width F.supp) : x u = 0 := (x.2 u).2 h

theorem ext (h : ∀ u, u.Width F.supp → x u = y u) : x = y := by
  refine Subtype.ext (funext fun u => ?_)
  by_cases hu : u.Width F.supp
  · exact h u hu
  · exact (x.outside hu).trans (y.outside hu).symm

theorem ext_add (hd : d.Width F.supp)
    (h : ∀ u, u.Width F.supp → x (u+d) = y (u+d)) : x = y :=
  ext (fun v hv => by simpa using h _ (hv.sub hd))

theorem zero_apply (u) : (0 : Total F) u = 0 := rfl
theorem add_apply (x y : Total F) (u) : (x+y) u = x u + y u := rfl

instance : SMul (Op T F.supp) (Total F) where
  smul s x := ⟨fun u => F.map (u-s.deg) u s.val (x (u-s.deg)), fun u => ⟨map_mem .., by
    intro hu
    have hu' : ¬ (u-s.deg).Width F.supp := fun h => hu (by simpa using h.add s.width)
    change F.map _ _ _ (x _) = 0
    rw [x.outside hu', map_zero]⟩⟩

theorem smul_apply (s : Op T F.supp) (x : Total F) (u) :
    (s • x) u = F.map (u-s.deg) u s.val (x (u-s.deg)) := rfl

theorem smul_add_at (u) (e : s.deg = d) (x : Total F) :
    (s • x) (u+d) = F.map u (u+d) s.val (x u) := by
  rw [smul_apply, e, add_sub_cancel_right]

open scoped Classical in
/-- Element in a single width. -/
def single {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) : Total F :=
  ⟨fun v => if v = u then e else 0, by
    intro v
    dsimp
    split
    · subst v; exact ⟨he,fun h => (h hu).elim⟩
    · exact ⟨Cut.zero_mem _,fun _ => rfl⟩⟩

theorem single_apply {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) :
    single hu he u = e := ite_eq_left rfl
theorem single_ne {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) (hne : v ≠ u) :
    single hu he v = 0 := ite_eq_right hne

open scoped Classical in
def project (u : HMat ℕ) (x : Total F) : Total F :=
  ⟨fun v => if v = u then x v else 0, by
    intro v
    dsimp
    split
    · exact x.2 v
    · exact ⟨Cut.zero_mem _,fun _ => rfl⟩⟩

theorem project_apply (u) (x : Total F) : project u x u = x u := ite_eq_left rfl
theorem project_ne (hne : v ≠ u) (x : Total F) : project u x v = 0 := ite_eq_right hne

theorem project_eq (u) (h : x u = y u) : project u x = project u y := by
  apply ext
  intro v _
  obtain rfl|hne := eq_or_ne v u
  · rw [project_apply, project_apply, h]
  · rw [project_ne hne, project_ne hne]

theorem project_single {e : C.El} (hu : u.Width F.supp) (he : e ∈ (F.obj u).full) :
    project u (single hu he) = single hu he := by
  apply ext
  intro v _
  obtain rfl|hne := eq_or_ne v u
  · exact project_apply ..
  · rw [project_ne hne, single_ne hu he hne]

def pr (u : HMat ℕ) : Total F →+ Total F where
  toFun := project u
  map_zero' := by
    apply ext
    intro v _
    obtain rfl|hne := eq_or_ne v u
    · exact project_apply ..
    · rw [project_ne hne, zero_apply]
  map_add' x y := by
    apply ext
    intro v _
    rw [add_apply]
    obtain rfl|hne := eq_or_ne v u
    · rw [project_apply, project_apply, project_apply, add_apply]
    · rw [project_ne hne, project_ne hne, project_ne hne, add_zero]

theorem project_smul (u) (s : Op T F.supp) (x : Total F) :
    project (u+s.deg) (s • x) = s • project u x := by
  apply ext_add s.width
  intro v _
  obtain rfl|hne := eq_or_ne v u
  · rw [project_apply, smul_add_at _ rfl, smul_add_at _ rfl, project_apply]
  · rw [project_ne (fun e => hne (add_right_cancel e)), smul_add_at _ rfl,
      project_ne hne, map_zero]

variable [T.Laws] [Full F]

instance : DistribMulAction (Op T F.supp) (Total F) where
  smul_zero s := ext (fun u _ => by rw [smul_apply, zero_apply, zero_apply, map_zero])
  smul_add s x y := ext (fun u _ => by
    rw [add_apply, smul_apply, smul_apply, smul_apply, add_apply, map_add])
  one_smul x := by
    apply ext
    intro u hu
    rw [smul_apply, Op.deg_one, Op.val_one, sub_zero, Full.lex.map_one (Full.mem hu)]
    exact Ob.id_apply (x.mem u)
  mul_smul s t x := by
    apply ext
    intro u hu
    rw [smul_apply, smul_apply, smul_apply, Op.val_mul, Op.deg_mul, ← sub_sub]
    have hv := hu.sub s.width
    rw [Full.lex.map_comp_apply (Full.mem (hv.sub t.width)) (Full.mem hv) (Full.mem hu)
          (by simpa using t.mem) (by simpa using s.mem)]

theorem reg (P : Pair d s t) : RegPair (Total F) s t where
  cancel {x y} hs ht := by
    apply ext
    intro u hu
    apply (Full.lex.lexAt (Full.mem hu) P.width.on P.step P.pencil).inj (x.mem u) (y.mem u)
    · rw [← smul_add_at _ P.fst, ← smul_add_at _ P.fst, hs]
    · rw [← smul_add_at _ P.snd, ← smul_add_at _ P.snd, ht]
  solve {x y} he := by
    have pointwise : ∀ u : HMat ℕ, ∃ e,
        (e ∈ (F.obj u).full ∧ (¬ u.Width F.supp → e = 0)) ∧
        (u.Width F.supp → F.map u (u+d) s.val e = x (u+d) ∧
          F.map u (u+d) t.val e = y (u+d)) := by
      intro u
      by_cases hu : u.Width F.supp
      · obtain ⟨e,h₁,h₂⟩ := (Full.lex.lexAt (Full.mem hu) P.width.on P.step P.pencil).lift
          (x.mem _) (y.mem _) (by rw [← smul_add_at _ P.snd, ← smul_add_at _ P.fst, he])
        exact ⟨e,⟨h₁,fun h => (h hu).elim⟩,fun _ => h₂⟩
      · exact ⟨0,⟨Cut.zero_mem _,fun _ => rfl⟩,fun h => (hu h).elim⟩
    choose f hf hg using pointwise
    let v : Total F := ⟨f,hf⟩
    refine ⟨v,ext_add P.width ?_,ext_add P.width ?_⟩
    · intro u hu
      rw [smul_add_at _ P.fst]
      exact (hg u hu).1.symm
    · intro u hu
      rw [smul_add_at _ P.snd]
      exact (hg u hu).2.symm

variable (F) in
def grading : Grading T F.supp (Total F) where
  pr := pr
  idem u x := project_eq u (project_apply u x)
  shift := project_smul
  reg := reg
  add {p q r} hp hq he x := by
    apply ext_add r.width
    intro u hu
    have hv := hu.add r.width
    have mp : p.val ∈ T.H (u+r.deg-u) := by rw [add_sub_cancel_left, ← hp]; exact p.mem
    have mq : q.val ∈ T.H (u+r.deg-u) := by rw [add_sub_cancel_left, ← hq]; exact q.mem
    rw [add_apply, smul_add_at _ rfl, smul_add_at _ hp, smul_add_at _ hq, he,
      Full.lex.map_add (Full.mem hu) (Full.mem hv) mp mq, Arr.add_apply ((F.map_on ..).par (F.map_on ..))]

/-- Surjectivity in a grade is epimorphicity of the row there. -/
theorem epi_iff (P : Pair d s t) (hu : u.Width F.supp) :
    (F.row u d s.val t.val).Epi ↔
    ∀ x, (grading F).Here (u+d+d) x → Hit s t x := by
  rw [row_epi_iff]
  have hv := hu.add P.width
  have hw := hv.add P.width
  constructor
  · intro h x hx
    obtain ⟨e,he,f,hf,eq⟩ := h _ (x.mem _)
    let a := single hv he
    let b := single hv hf
    have point : x (u+d+d) = (s • a + t • b) (u+d+d) := by
      unfold a b
      rw [add_apply, smul_add_at _ P.fst, smul_add_at _ P.snd, single_apply, single_apply, eq]
    have proj : x = (grading F).pr (u+d+d) (s • a + t • b) :=
      hx.symm.trans (project_eq _ point)
    rw [map_add, (grading F).shift' _ P.fst, (grading F).shift' _ P.snd] at proj
    exact ⟨_,_,proj⟩
  · intro h e he
    obtain ⟨a,b,eq⟩ := h (single hw he) (project_single hw he)
    refine ⟨_,a.mem _,_,b.mem _,?_⟩
    rw [← smul_add_at _ P.fst, ← smul_add_at _ P.snd, ← add_apply, ← eq, single_apply]

variable {B : Set (HMat ℕ)}

theorem axes (h : (F.overDom B).RawEx) : (grading F).Axes B := by
  intro i hi
  obtain ⟨q,s,t,hq,p,ex⟩ := h.exists_ex hi
  have hd : (q • diagId {i}).Width F.supp :=
    ((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul _
  have P := pair hd.on ((Step.axis i).rat_smul hq.le) p
  exact ⟨q,_,_,hq,P,⟨hd,P.step.nonneg,fun hu => h.stepRat hu hi hq.le⟩,
    fun u hu => (epi_iff P (h.width hu)).mp (ex u hu).epi⟩

theorem ex_hull (h : (F.overDom B).RawEx) :
    Ex (F.overDom (hull F.supp B)) where
  toLex := restrictLex Full.lex (fun _ hu => Full.mem hu.1) h.toGrid.hull
  epi hu hon hs p := by
    have P := pair (S := F.supp) hon hs p
    exact (epi_iff P hu.1).mpr (fun _ => (grading F).surj h.toGrid (axes h) P hu)

end Total

/-- Lex extension gives Ex extension over the upper hull. -/
theorem extension_ex [T.Laws] (hf : F.RawEx)
    {G : Pen T C} (hs : G.supp = F.supp) (hd : G.dom = all F.supp)
    (e : G.EqOn F F.dom) (hg : Lex G) :
    Ex (G.overDom (hull F.supp F.dom)) := by
  have : Full G := ⟨hg,by rw [hd, hs]; exact fun hu => hu⟩
  rw [← hs]
  apply Total.ex_hull

  have sub : F.dom ⊆ G.dom := fun _ hu => by rw [hd]; exact hf.width hu
  have gr : Grid G.supp F.dom := hs.symm ▸ hf.toGrid
  refine { gr, hg.toAct.overDom sub with exists_ex := ?_ }
  intro i hi
  obtain ⟨q,s,t,hq,p,h⟩ := hf.exists_ex (i := i) (by rw [← hs]; exact hi)
  refine ⟨q,s,t,hq,p,?_⟩
  intro u hu
  have hv := hf.stepRat hu (hs ▸ hi) hq.le
  have hw := hf.stepRat hv (hs ▸ hi) hq.le
  change ExAt G u _ s t
  rw [ExAt, e.col hu hv p, e.row hv hw p]
  exact h u hu

end Conjectures.Bsd.TowerUnified.Pen.Proof

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Pencil/Extend and Core.
   Linear descent follows the proof in ClosureVmarkPenRawexExtension. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 (Sheet KB)
open SeedC03.Sheet
open SeedEcTower (Tower HMat QMat)
open TowerUnified (Pen)
open RadcomMegaC07C08
open scoped Classical

open TowerUnified.Pen RadcomMegaC07C08.PenExt
variable {T : Tower} [T.Laws] {C : Sheet} {F : Pen T C}

theorem fills_exists [C.Reg] (h : RawEx F) : ∃ G, Fills G F := by
  have r : F.RawEx :=
    { toGrid := h.toGrid, map_one := h.map_one, map_add := h.map_add,
      map_comp := h.map_comp, exists_ex := h.exists_ex }
  obtain ⟨G, hs, hd, e, g⟩ := Pen.Proof.extension_lex r.rawLex
  exact ⟨G, e, g, hs, hd, fun _ => Pen.Proof.extension_ex r hs hd e g⟩

theorem up_ex [C.Reg] (h : RawEx F) : Ex (up F) := by
  have e := fills_exists h
  have eq : fill F = e.choose := by
    unfold fill
    rw [dite_eq_left e]
    exact (show ∀ K : Pen T C, Fills K F →
      { K with supp := F.supp, dom := Pen.all F.supp } = K from
        fun K hK => by rw [← hK.dom, ← hK.supp]) _ e.choose_spec
  unfold up
  rw [eq]
  exact e.choose_spec.ex h

lemma linear_of_le [C.Linear KB] {u v : HMat ℕ} (h : Lex F) (hu : u ∈ F.dom) (hv : v ∈ F.dom)
    (hle : u ≤ v) (a : KB)
    (ha : F.map v v (algebraMap KB T.A a) = (F.obj v).sca a) :
    F.map u u (algebraMap KB T.A a) = (F.obj u).sca a := by
  let z := algebraMap KB T.A a
  refine h.toDomain.walk_down (P := fun w => F.map w w z = (F.obj w).sca a) hu hv hle ha ?_
  intro w hw d hd hs hwd
  have hd' := h.toDomain.add_step hw hd hs
  have hz (u) : z ∈ T.H (u-u) := by rw [sub_self]; exact T.scalar_mem a
  have eq {r} (hr : r ∈ T.H (w+d-w)) :
      (F.map w (w+d) r).comp (F.map w w z) = (F.map w (w+d) r).comp ((F.obj w).sca a) := by
    rw [h.map_comp hw hw hd' (hz w) hr, mul_comm,
      ← h.map_comp hw hd' hd' hr (hz (w+d)), hwd,
      Arr.sca_comp _ (tgt_map ..), Arr.comp_sca _ (src_map ..)]
  obtain ⟨s, t, p⟩ := T.exists_pencil hs
  have hsA := (F.obj w).sca_on a
  exact Arr.ext ((F.src_map ..).trans hsA.src.symm) ((F.tgt_map ..).trans hsA.tgt.symm) fun x =>
    (h.lexAt hw hd hs p).inj (F.map_mem _ _ _ x) (hsA.apply_mem x)
      (Arr.congr_apply (eq (p.left_at w)) x)
      (Arr.congr_apply (eq (p.right_at w)) x)

end Conjectures.Bsd.S3V5C07ProdAct

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C07/B/Joint/Theory, Pencil/Positive/Product and Move/Calibrate.
   The upper closure is the full positive definite domain. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 SeedC03.Sheet SeedC04 RadcomMegaC07C08 RadcomC06Faithful
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08.CohExt (rVertexStrict marker nmarker)
open CohExt (ract ob_vertex_star arr_vertex_star)
open ClosureC07KernelAux (arr_addT arr_compT arr_idT mul_add_arr)

/- The next four lemmas adapt the earlier S3_12E_03_Joint and S3_12D_01_Push
   arguments to the merged extension library and its arrow namespace. -/
section
theorem pd_add {y z : Finset ℕ} (hd : Disjoint y z)
    {A C : SeedEcTower.HMat ℕ} (ha : A ∈ PenExt.pdDom y) (hc : C ∈ PenExt.pdDom z) :
    A + C ∈ PenExt.pdDom (y ∪ z) := by
  obtain ⟨a, pa, la⟩ := ha.2.exists_rat_pos_lower ha.1.on
  obtain ⟨c, pc, lc⟩ := hc.2.exists_rat_pos_lower hc.1.on
  refine ⟨(ha.1.mono Finset.subset_union_left).add (hc.1.mono Finset.subset_union_right),
    ((SeedEcTower.HMat.posDefOn_diagId _).rat_smul (lt_min pa pc)).of_le ?_⟩
  rw [SeedEcTower.HMat.diagId_union hd, smul_add]
  exact add_le_add
    ((smul_le_smul_of_nonneg_right (min_le_left a c) (SeedEcTower.HMat.diagId_nonneg y)).trans la)
    ((smul_le_smul_of_nonneg_right (min_le_right a c) (SeedEcTower.HMat.diagId_nonneg z)).trans lc)

set_option maxHeartbeats 750000 in
theorem pd_hull {y z : Finset ℕ} (hd : Disjoint y z) :
    TowerUnified.Pen.hull (y ∪ z) (PenExt.boxDom (PenExt.pdDom y) (PenExt.pdDom z)) =
      PenExt.pdDom (y ∪ z) := by
  ext D
  constructor
  · rintro ⟨hw, _, ⟨A, ha, C, hc, rfl⟩, hle⟩
    exact ⟨hw, (pd_add hd ha hc).2.of_le hle⟩
  intro h
  obtain ⟨q, hp, hq⟩ := h.2.exists_rat_pos_lower h.1.on
  have mem (s : Finset ℕ) : q • SeedEcTower.HMat.diagId s ∈ PenExt.pdDom s :=
    ⟨(SeedEcTower.HMat.Width.diagId s).rat_smul q, (SeedEcTower.HMat.posDefOn_diagId s).rat_smul hp⟩
  exact ⟨h.1, _, ⟨_, mem y, _, mem z, by rw [SeedEcTower.HMat.diagId_union hd, smul_add]⟩, hq⟩

variable {T : Tower}
theorem shortMap {C D : Sheet} (L : C.Map D) [L.Total] [L.PP]
    {a b : C.Arr} (h : ShortExact a b) : ShortExact (L.arr a) (L.arr b) where
  mid := by rw [L.tgt_arr, L.src_arr, h.mid]
  eq := by rw [← ClosureC07KernelAux.cut_imT L, ← ClosureC07KernelAux.cut_kerT L, h.eq]
  mono := ClosureC07KernelAux.mono_arrT L h.mono
  epi := ClosureC07KernelAux.epi_arrT L h.epi

theorem penShort {C D : Sheet} (L : C.Map D) [L.Total] [L.PP] [L.StrictAdd]
    {H : TowerUnified.Pen T C} {J : TowerUnified.Pen T D}
    (maps : ∀ u v s, J.map u v s = L.arr (H.map u v s)) {u d s t}
    (h : ShortExact (H.col u d s t) (H.row u d s t)) :
    ShortExact (J.col u d s t) (J.row u d s t) := by
  have hc : L.arr (H.col u d s t) = J.col u d s t := by
    unfold TowerUnified.Pen.col
    rw [maps, maps, ClosureC07KernelAux.arr_pairT L
      ((H.src_map ..).trans (H.src_map ..).symm)]
  have hr : L.arr (H.row u d s t) = J.row u d s t := by
    unfold TowerUnified.Pen.row
    rw [maps, maps, ClosureC07KernelAux.arr_copairT L
      (f := -H.map (u + d) (u + d + d) t) (g := H.map (u + d) (u + d + d) s)
      (by rw [Arr.tgt_neg, H.tgt_map, H.tgt_map]), ClosureC07KernelAux.arr_negT]
  rw [← hc, ← hr]
  exact shortMap L h

end

section
variable {T : Tower} {C D : Sheet} {H : Pen T C} (L : C.Map D) [L.Total] [L.PP] [L.StrictAdd]

theorem push_ex (h : PenExt.Ex H) : PenExt.Ex (H.push L) := by
  have e {u d s t} (hu : u ∈ H.dom) (hd : d.On H.supp) (hs : d.Step) (hp : T.Pencil d s t) :
      PenExt.ExAt (H.push L) u d s t :=
    penShort L (H := H) (J := H.push L) (fun _ _ _ => rfl)
      ⟨(h.lexAt hu hd hs hp).exact, (h.lexAt hu hd hs hp).mono, h.epi hu hd hs hp⟩
  exact
    { toDomain := h.toDomain
      map_one := fun hu => (congrArg L.arr (h.map_one hu)).trans (arr_idT _ _)
      map_add := fun hu hv hs ht =>
        (congrArg L.arr (h.map_add hu hv hs ht)).trans (arr_addT _ (pen_par ..))
      map_comp := fun hu hv hw hs ht =>
        (arr_compT L (by rw [Pen.tgt_map, Pen.src_map])).symm.trans
          (congrArg L.arr (h.map_comp hu hv hw hs ht))
      lexAt := fun hu hd hs hp => ⟨(e hu hd hs hp).mono, (e hu hd hs hp).toExact⟩
      epi := fun hu hd hs hp => (e hu hd hs hp).epi }
end

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {h : SeedEcTower.Color} {v : VMark T h W P}
  {y z : Finset ℕ}

theorem joint_dom (hv : v.Actions y) (hd : Disjoint y z) :
    (joint v z).dom = PenExt.pdDom (y ∪ z) := by
  change Pen.hull (v.V.supp ∪ z) (PenExt.boxDom v.V.dom (PenExt.pdDom z)) = _
  rw [hv.pd_supp, hv.pd_dom, pd_hull hd]

theorem slot_dom (hv : v.Actions y) (hd : Disjoint y z) (B w) :
    (slot v z B w).dom = PenExt.pdDom (y ∪ z) := joint_dom hv hd

variable [T.Laws]

theorem vertex_pd (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u))
    (hex : RawEx (boxAct v.V (nmarker W T z) (ract W P))) (i : SlotV) :
    PenExt.PD (vertex v z i) (y ∪ z) := by
  let L := rVertexStrict W P i
  let : L.StrictAdd := (rack W P).add i
  have ex : PenExt.Ex (vertex v z i) := push_ex L (up_ex hex)
  have hprod := vertex_product hv hf hd hm hn i
  refine ⟨ex, ⟨?_⟩, congrArg (· ∪ z) hv.pd_supp, joint_dom hv hd⟩
  intro u hu a
  change u ∈ Pen.hull (v.V.supp ∪ z) (PenExt.boxDom v.V.dom (PenExt.pdDom z)) at hu
  obtain ⟨r,hr,hw,hle⟩ := hex.cofinal ⟨_,hu.2.choose_spec.1⟩ u hu.1
  change r ∈ PenExt.boxDom v.V.dom (PenExt.pdDom z) at hr
  obtain ⟨A,ha,C,hc,rfl⟩ := hr
  apply linear_of_le ex.toLex hu (hprod.mem ha hc) hle a
  have e := hprod.map ha ha hc hc (T.scalar_at A a) (T.one_at C)
  rw [mul_one, hm.map_one hc] at e
  rw [e, hprod.obj ha hc, Compatible.tensor]
  exact congrArg (· * ((marker W T z).obj C).id) ((hv.pd_linear ha a).2 i)

theorem slot_pd (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u))
    (hex : RawEx (boxAct v.V (nmarker W T z) (ract W P))) (B w) :
    PenExt.PD (slot v z B w) (y ∪ z) :=
  vertex_pd hv hf hd hm hn hex (.slot B w)

end Conjectures.Bsd.S3V5C07ProdAct

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Pencil/Positive/Product and Knit.
   The diagonal axes preserve both positive domains. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 (Sheet KB)
open SeedC03.Sheet
open SeedEcTower (Tower HMat QMat)
open TowerUnified (Pen)
open RadcomMegaC07C08
open scoped Classical

open SeedEcTower.HMat (diagId Width Step)
open RadcomMegaC07C08.PenExt (pdDom ExAt boxDom)
variable {S U : Finset ℕ} {u v d : HMat ℕ} {i : ℕ}

theorem step_pd (hu : u ∈ pdDom S) (hi : i ∈ S) {q : ℚ} (hq : 0 ≤ q) :
    u + q • diagId {i} ∈ pdDom S := by
  have h := ((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul q
  exact ⟨hu.1.add h, hu.2.of_le (le_add_of_nonneg_right ((Step.axis i).rat_smul hq).nonneg)⟩

theorem lower_pd (hu : u ∈ pdDom S) {a q : ℚ} (ha : a • diagId S ≤ u)
    (h : q < a) : u - (q : ℝ) • diagId S ∈ pdDom S := by
  rw [Rat.cast_smul_eq_qsmul ℝ]
  refine ⟨hu.1.sub ((Width.diagId S).rat_smul _),
    ((HMat.posDefOn_diagId S).rat_smul (sub_pos.mpr h)).of_le ?_⟩
  rw [sub_smul]
  exact sub_le_sub ha le_rfl

set_option maxHeartbeats 650000 in
theorem box_grid (hd : Disjoint S U) : Pen.Grid (S ∪ U) (boxDom (pdDom S) (pdDom U)) where
  width := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact (pd_add hd hu hv).1
  lower := by
    rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨a,pa,ha⟩ := hu.2.exists_rat_pos_lower hu.1.on
    obtain ⟨b,pb,hb⟩ := hv.2.exists_rat_pos_lower hv.1.on
    obtain ⟨q,pq,hq⟩ := exists_between (lt_min pa pb)
    refine ⟨q,pq,_,lower_pd hu ha (lt_min_iff.mp hq).1,_,lower_pd hv hb (lt_min_iff.mp hq).2,?_⟩
    rw [HMat.diagId_union hd,smul_add,add_sub_add_comm]
  step := by
    rintro _ i ⟨u,hu,v,hv,rfl⟩ hi q hq
    rw [Rat.cast_smul_eq_qsmul ℝ]
    rcases Finset.mem_union.mp hi with hi | hi
    · exact ⟨_,step_pd hu hi hq,_,hv,add_right_comm u v _⟩
    · exact ⟨_,hu,_,step_pd hv hi hq,add_assoc u v _⟩

variable {T : Tower} {C : Sheet} {H : Pen T C}
  {D E : Set (HMat ℕ)} {X Y : HMat ℕ → Pen T C} {s t : T.A}

theorem slice_left (k : Slices H D E X Y)
    (hu : u ∈ D) (hu' : u+d ∈ D) (hu'' : u+d+d ∈ D) (hv : v ∈ E)
    (p : T.Pencil d s t) (h : ExAt (X v) u d s t) : ExAt H (u+v) d s t := by
  unfold ExAt Pen.col Pen.row
  rw [add_right_comm u v d, add_right_comm (u+d) v d,
    k.map_left hu hu' hv (p.left_at u), k.map_left hu hu' hv (p.right_at u),
    k.map_left hu' hu'' hv (p.right_at _), k.map_left hu' hu'' hv (p.left_at _)]
  exact h

theorem slice_right (k : Slices H D E X Y)
    (hu : u ∈ D) (hv : v ∈ E) (hv' : v+d ∈ E) (hv'' : v+d+d ∈ E)
    (p : T.Pencil d s t) (h : ExAt (Y u) v d s t) : ExAt H (u+v) d s t := by
  unfold ExAt Pen.col Pen.row
  rw [add_assoc u v d, add_assoc u (v+d) d,
    k.map_right hu hv hv' (p.left_at v), k.map_right hu hv hv' (p.right_at v),
    k.map_right hu hv' hv'' (p.right_at _), k.map_right hu hv' hv'' (p.left_at _)]
  exact h

theorem knit_raw [T.Laws] (hd : Disjoint S U)
    (k : Knits S U (pdDom S) (pdDom U) X Y)
    (l : ∀ ⦃u v d s t⦄, u ∈ pdDom S → v ∈ pdDom U → d.On S → d.Step →
      T.Pencil d s t → ExAt (X v) u d s t)
    (r : ∀ ⦃u v d s t⦄, u ∈ pdDom S → v ∈ pdDom U → d.On U → d.Step →
      T.Pencil d s t → ExAt (Y u) v d s t) :
    RawEx (knit S U (pdDom S) (pdDom U) X Y) := by
  have a := k.spec.1
  have b := k.spec.2
  refine { toGrid := box_grid hd, map_one := a.map_one, map_add := a.map_add,
           map_comp := a.map_comp, exists_ex := ?_ }
  intro i hi
  obtain ⟨s,t,p⟩ := T.exists_pencil (Step.axis i)
  refine ⟨1,s,t,one_pos, by simpa using p, ?_⟩
  rw [one_smul]
  change i ∈ S ∪ U at hi
  have plus {A : HMat ℕ} {B} (h : A ∈ pdDom B) (h' : i ∈ B) : A + diagId {i} ∈ pdDom B := by
    simpa using step_pd h h' (q := 1) zero_le_one
  rintro _ ⟨u,hu,v,hv,rfl⟩
  rcases Finset.mem_union.mp hi with hi | hi
  · have ha := plus hu hi
    exact slice_left b hu ha (plus ha hi) hv p
      (l hu hv ((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).on (Step.axis i) p)
  · have ha := plus hv hi
    exact slice_right b hu hv ha (plus ha hi) p
      (r hu hv ((Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).on (Step.axis i) p)

end Conjectures.Bsd.S3V5C07ProdAct

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Cat/Tensor/Plus, Cat/Maps and Pencil/Action.
   Compare the two biproducts for a total additive functor.
   The argument generalizes the mulPlus identities in ClosureC07KernelTheory.SheetOps. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct.Functor
open SeedC03 SeedC03.Sheet ClosureC07KernelAux
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08

variable {C D : Sheet} (L : C.Map D) [L.Total] {f g : C.Arr}

def cmp (X Y : C.Ob) : D.Arr := (L.arr (X.fst Y)).pair (L.arr (X.snd Y))

omit [L.Total] in
theorem cmp_src (X Y) : (cmp L X Y).src = L.ob (X.plus Y) := L.src_arr _
omit [L.Total] in
theorem cmp_tgt (X Y) : (cmp L X Y).tgt = (L.ob X).plus (L.ob Y) := by
  rw [cmp, tgt_pair, L.tgt_arr, L.tgt_arr, tgt_fst, tgt_snd]

theorem cmp_inl (X Y) : Arr.comp (cmp L X Y) (L.arr (X.inl Y)) = (L.ob X).inl (L.ob Y) := by
  rw [cmp, pair_comp (by rw [L.src_arr, L.src_arr, src_fst, src_snd]),
      ← arr_compT L rfl, ← arr_compT L rfl, fst_comp_inl, snd_comp_inl, arr_idT, arr_zeroT]
  refine Arr.ext rfl rfl fun x => ?_
  rw [pair_apply (f := (L.ob X).id) (g := (L.ob X).zero (L.ob Y)) rfl,
    Ob.tgt_id, Ob.tgt_zero, Ob.zero_apply, zip_zero_right]
  exact Arr.apply_id (src_inl (L.ob X) (L.ob Y)) x

theorem cmp_inr (X Y) : Arr.comp (cmp L X Y) (L.arr (X.inr Y)) = (L.ob X).inr (L.ob Y) := by
  rw [cmp, pair_comp (by rw [L.src_arr, L.src_arr, src_fst, src_snd]),
      ← arr_compT L rfl, ← arr_compT L rfl, fst_comp_inr, snd_comp_inr, arr_idT, arr_zeroT]
  refine Arr.ext rfl rfl fun x => ?_
  rw [pair_apply (f := (L.ob Y).zero (L.ob X)) (g := (L.ob Y).id) rfl,
    Ob.tgt_id, Ob.tgt_zero, Ob.zero_apply, zip_zero_left]
  exact Arr.apply_id (src_inr (L.ob X) (L.ob Y)) x

theorem cmp_iso (X Y) : (cmp L X Y).Iso := by
  let k := (L.arr (X.inl Y)).copair (L.arr (X.inr Y))
  have ht : (L.arr (X.inl Y)).tgt = (L.arr (X.inr Y)).tgt := by
    rw [L.tgt_arr,L.tgt_arr,tgt_inl,tgt_inr]
  refine ⟨mono_of_left_inv (g := k) ?_,epi_of_right_inv (g := k) ?_⟩
  · rw [cmp_src, cmp]
    unfold k
    rw [copair_pair ht (by rw [L.src_arr,L.src_arr,src_fst,src_snd])
        (by rw [L.tgt_arr,L.src_arr,tgt_fst,src_inl])
        (by rw [L.tgt_arr,L.src_arr,tgt_snd,src_inr]),
      ← arr_compT L rfl, ← arr_compT L rfl, ← arr_addT L (f := (X.inl Y).comp (X.fst Y)) (g := (X.inr Y).comp (X.snd Y)) ⟨rfl,rfl⟩,
      inl_fst_add_inr_snd, arr_idT]
  · unfold k
    rw [cmp_tgt, comp_copair ht, cmp_inl, cmp_inr]
    refine Arr.ext rfl rfl fun z => ?_
    rw [copair_apply (f := (L.ob X).inl (L.ob Y)) (g := (L.ob X).inr (L.ob Y)) rfl]
    exact D.pair_fst_snd (L.ob X) (L.ob Y) z

theorem cmp_pair (hs : f.src = g.src) :
    Arr.comp (cmp L f.tgt g.tgt) (L.arr (f.pair g)) = (L.arr f).pair (L.arr g) := by
  rw [cmp, pair_comp (by rw [L.src_arr,L.src_arr,src_fst,src_snd]),
    ← arr_compT L rfl, ← arr_compT L rfl, fst_comp_pair hs, snd_comp_pair hs]

theorem copair_cmp (ht : f.tgt = g.tgt) :
    Arr.comp ((L.arr f).copair (L.arr g)) (cmp L f.src g.src) = L.arr (f.copair g) := by
  rw [cmp, copair_pair (by rw [L.tgt_arr,L.tgt_arr,ht])
      (by rw [L.src_arr,L.src_arr,src_fst,src_snd])
      (by rw [L.tgt_arr,L.src_arr,tgt_fst])
      (by rw [L.tgt_arr,L.src_arr,tgt_snd]),
    ← arr_compT L rfl, ← arr_compT L rfl, ← arr_addT L (f := f.comp (f.src.fst g.src)) (g := g.comp (f.src.snd g.src)) ⟨rfl,ht⟩]
  rfl

theorem short_iso {i p j : D.Arr} (a : j.Iso) (hi : i.tgt = j.src) (hp : j.tgt = p.src)
    (h : ShortExact i (p.comp j)) : ShortExact (j.comp i) p := by
  refine ⟨⟨hp, ?_⟩, mono_comp a.1 h.mono hi, ?_⟩
  · rw [Arr.im_comp, h.eq, Arr.ker_comp hp]
    exact Arr.map_comap_of_le (p.ker_le_full.trans (by rw [← hp,epi_im_full a.2]))
  · exact le_antisymm p.im_le_full ((le_of_eq (epi_im_full h.epi).symm).trans (Arr.im_comp_le_im p j))

theorem push_short {T : Tower} {F : Pen T C} {u d s t}
    (h : ShortExact (L.arr (F.col u d s t)) (L.arr (F.row u d s t))) :
    PenExt.ExAt (F.push L) u d s t := by
  let X := F.obj (u+d)
  have i : (L.arr (F.col u d s t)).tgt = (cmp L X X).src := by
    rw [L.tgt_arr, Pen.col, tgt_pair, F.tgt_map, F.tgt_map, cmp_src]
  have p : (cmp L X X).tgt = ((F.push L).row u d s t).src := by
    rw [cmp_tgt, Pen.row, src_copair, Arr.src_neg, Pen.src_map, Pen.src_map]
    rfl
  have hc : (F.push L).col u d s t = (cmp L X X).comp (L.arr (F.col u d s t)) := by
    have hc := cmp_pair L (f := F.map u (u+d) s) (g := F.map u (u+d) t)
      (by rw [F.src_map,F.src_map])
    rw [F.tgt_map,F.tgt_map] at hc
    exact hc.symm
  have hr : ((F.push L).row u d s t).comp (cmp L X X) = L.arr (F.row u d s t) := by
    have hr := copair_cmp L (f := -F.map (u+d) (u+d+d) t) (g := F.map (u+d) (u+d+d) s)
      (by rw [Arr.tgt_neg,F.tgt_map,F.tgt_map])
    rw [arr_negT, Arr.src_neg, F.src_map,F.src_map] at hr
    exact hr
  unfold PenExt.ExAt
  rw [hc]
  exact short_iso (cmp_iso L X X) i p (by rw [hr]; exact h)

end Conjectures.Bsd.S3V5C07ProdAct.Functor

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Cat/Maps/TotalTensor and C04/Exact/Action.
   Transfer exact sequences through the faithful tape at width one.
   Tensor functors follow the maps of ClosureC08OptimizerTheory.M14_Wave. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct.Functor
open SeedC03 SeedC03.Sheet ClosureC07KernelAux
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08
open SeedC03.HeckeWeil.AR

section
variable {C : Sheet} [C.Tensor]

def tensorLeft (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := X*Y
  arr f := X.id * f
  src_arr _ := Tensor.src_mul ..
  tgt_arr _ := Tensor.tgt_mul ..
  arr_id' _ _ := (Tensor.id_mul ..).symm
  arr_add' _ _ p _ _ := mul_add_arr _ p
  arr_comp' _ _ t _ _ _ := id_mul_comp _ t

def tensorRight (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := Y*X
  arr f := f * X.id
  src_arr _ := Tensor.src_mul ..
  tgt_arr _ := Tensor.tgt_mul ..
  arr_id' _ _ := (Tensor.id_mul ..).symm
  arr_add' _ _ p _ _ := add_mul_arr p _
  arr_comp' _ _ t _ _ _ := comp_mul_id t _

instance (X : C.Ob) : (tensorLeft X).Total := ⟨fun _ => trivial⟩
instance (X : C.Ob) : (tensorRight X).Total := ⟨fun _ => trivial⟩

variable [C.Rectangle] [C.RightExact] {T : Tower} {F : Pen T C}
    {u d : SeedEcTower.HMat ℕ} {s t : T.A} {X : C.Ob}

theorem left_seq (hx : X.Flat) (h : PenExt.ExAt F u d s t) :
    PenExt.ExAt (F.push (tensorLeft X)) u d s t :=
  push_short (tensorLeft X) (EvalReduction.Core.KdLocal.tensor_seq_l hx h)

theorem right_seq (hx : X.Flat) (h : PenExt.ExAt F u d s t) :
    PenExt.ExAt (F.push (tensorRight X)) u d s t :=
  push_short (tensorRight X) (EvalReduction.Core.KdLocal.tensor_seq_r hx h)
end

variable {C D : Sheet} (L : C.Map D) [L.Total] [L.PP] [L.Reflects]

theorem reflect_short {a b : C.Arr} (mid : a.tgt = b.src)
    (test : ShortExact (L.arr a) (L.arr b)) : ShortExact a b := by
  have eq {X : C.Ob} {U V : C.Cut} (hu : U ≤ X.full) (hv : V ≤ X.full)
      (h : L.cut U = L.cut V) : U = V :=
    le_antisymm (Map.Reflects.le_of (F := L) (Map.Total.all X) hu hv h.le)
      (Map.Reflects.le_of (F := L) (Map.Total.all X) hv hu h.ge)
  refine ⟨⟨mid, eq a.im_le_full (by rw [mid]; exact b.ker_le_full) ?_⟩,
    eq a.ker_le_full bot_le ?_, eq b.im_le_full le_rfl ?_⟩
  · rw [cut_imT, cut_kerT, test.eq]
  · rw [cut_kerT, cut_botT]
    exact test.mono
  · rw [cut_imT, cut_fullT, ← L.tgt_arr]
    exact test.epi

theorem reflect_pen [L.StrictAdd] {T : Tower} {H : Pen T C} {J : Pen T D}
    (maps : ∀ u v s, J.map u v s = L.arr (H.map u v s))
    {u d s t} (test : PenExt.ExAt J u d s t) : PenExt.ExAt H u d s t := by
  apply reflect_short L
  · unfold Pen.col Pen.row
    rw [ClosureC07KernelAux.tgt_pair, ClosureC07KernelAux.src_copair, Arr.src_neg,
      H.tgt_map, H.tgt_map, H.src_map, H.src_map]
  · unfold PenExt.ExAt Pen.col Pen.row at test
    rw [maps, maps, maps, maps, ← arr_negT, ← arr_pairT L (by rw [H.src_map,H.src_map]),
      ← arr_copairT L (by rw [Arr.tgt_neg,H.tgt_map,H.tgt_map])] at test
    exact test

end Conjectures.Bsd.S3V5C07ProdAct.Functor

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C07/B/Joint/Theory and Pencil/Action.
   Exactness on the tape at width one detects exactness in the rack. -/

noncomputable section
namespace Conjectures.Bsd.S3V5C07ProdAct
open SeedC03 SeedC03.Sheet SeedC04 RadcomMegaC07C08 RadcomC06Faithful
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08.CohExt (rVertexStrict marker nmarker)
open CohExt (ract ob_vertex_star arr_vertex_star)
open ClosureC07KernelAux (arr_addT arr_compT arr_idT mul_add_arr)

open SpineP677
open RadcomMegaC07C08.CohExt (rActOb)
open PenExt (ExAt)
open Conjectures.Bsd.S3V5C07ProdAct.Functor (reflect_pen tensorLeft tensorRight left_seq right_seq)

section
variable {T : Tower} {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]
  {u d : SeedEcTower.HMat ℕ} {s t : T.A}

theorem seq_left {F : Pen T (R W P)} (Y : (cohN W).Ob)
    (h : ExAt F u d s t) : ExAt (actR F (ract W P) Y) u d s t := by
  let L := rVertexStrict W P (.tape 1)
  let : L.StrictAdd := (rack W P).add _
  let : L.Reflects := CohExt.reflects_tape_one W P
  have hy : W.Neutral Y.1 := Y.2
  have a := penShort L (H := F) (J := F.push L) (fun _ _ _ => rfl) h
  have b := right_seq (F := F.push L) (u := u) (d := d) (s := s) (t := t) hy.bundle.flat a
  exact reflect_pen L (H := actR F (ract W P) Y) (J := (F.push L).push (tensorRight Y.1))
    (fun r r' k => by
      change L.arr (F.map r r' k) * Y.1.id = L.arr ((ract W P).arr _ _)
      rw [arr_vertex_star, arr_idT]
      rfl) b

theorem seq_right {G : Pen T (cohN W)} (X : (R W P).Ob)
    (h : ExAt (G.push (cohNIncl W)) u d s t) : ExAt (actL G (ract W P) X) u d s t := by
  let L := rVertexStrict W P (.tape 1)
  let : L.StrictAdd := (rack W P).add _
  let : L.Reflects := CohExt.reflects_tape_one W P
  have hx : W.Neutral (L.ob X) := (CohExt.isRF W P X).tape.neutral 1
  have b := left_seq hx.bundle.flat h
  exact reflect_pen L (H := actL G (ract W P) X)
    (J := (G.push (cohNIncl W)).push (tensorLeft (L.ob X)))
    (fun r r' k => by
      change (L.ob X).id * (cohNIncl W).arr (G.map r r' k) = L.arr ((ract W P).arr _ _)
      rw [arr_vertex_star, arr_idT]) b

end

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {h : SeedEcTower.Color} {v : VMark T h W P}
  {y z : Finset ℕ}

theorem marker_ex (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u))
    {u d s t} (hu : u ∈ (marker W T z).dom) (hd : d.On z) (hs : d.Step) (hp : T.Pencil d s t) :
    ExAt ((nmarker W T z).push (cohNIncl W)) u d s t := by
  have hx := hm.lexAt hu hd hs hp
  have hv := hm.toDomain.add_step hu hd hs
  have hw := hm.toDomain.add_step hv hd hs
  unfold ExAt Pen.col Pen.row
  simp only [Pen.push, widen_map hn hu hv, widen_map hn hv hw]
  exact ⟨hx.exact, hx.mono, hm.epi hu hd hs hp⟩

variable [T.Laws]

theorem marker_raw (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u)) :
    RawEx (boxAct v.V (nmarker W T z) (ract W P)) := by
  let X := fun r => actR v.V (ract W P) ((nmarker W T z).obj r)
  let Y := fun u => actL (nmarker W T z) (ract W P) (v.V.obj u)
  have h : Knits v.V.supp z v.V.dom (PenExt.pdDom z) X Y := marker_knits hv hf hd hm hn
  change RawEx (knit v.V.supp z v.V.dom (PenExt.pdDom z) X Y)
  rw [hv.pd_supp, hv.pd_dom] at h ⊢
  apply knit_raw hd h
  · intro u r d s t hu hr hd' hs hp
    rw [← hv.pd_dom] at hu
    rw [← hv.pd_supp] at hd'
    obtain ⟨m,e,p⟩ := hv.pd hu hd' hs hp
    exact seq_left _ ⟨e,m,p⟩
  · intro u r d s t hu hr hd' hs hp
    exact seq_right _ (marker_ex hm hn hr hd' hs hp)

theorem marker_slot (hv : v.Actions y) (hf : v.V.Act)
    (hd : Disjoint y z) (hm : PenExt.PD (marker W T z) z)
    (hn : ∀ ⦃u⦄, u ∈ (marker W T z).dom → W.Neutral ((marker W T z).obj u)) (B w) :
    PenExt.PD (slot v z B w) (y ∪ z) ∧
    PenExt.Product (slot v z B w) (v.vertical B w) (marker W T z) :=
  ⟨slot_pd hv hf hd hm hn (marker_raw hv hf hd hm hn) B w, slot_product hv hf hd hm hn B w⟩

end Conjectures.Bsd.S3V5C07ProdAct

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/Pencil/Core, Proof/Reach and Proof/Descent.
   Use the merged cone descent and width walk. -/

noncomputable section
namespace Conjectures.Bsd.TowerUnified.Pen
open SeedC03 (Sheet)
open SeedC03.Sheet
open SeedEcTower (HMat Tower)
open RadcomMegaC07C08.PenExt
open Proof

variable {T : Tower} {C : Sheet} {F G : Pen T C} {D : Set (HMat ℕ)}
  {r : HMat ℕ → C.Arr}

theorem hom_cone {u : HMat ℕ} (hf : F.Act)
    (hr : F.HomOn G r D) (hD : D ⊆ F.dom) (hu : u ∈ F.dom) :
    Cone G D (F.obj u) u (fun v f => (r v).comp (F.map u v f)) where
  on hv _ := ⟨F.src_map ..,(hr.on hv).tgt⟩
  add hv hs ht := by
    rw [hf.map_add hu (hD hv) hs ht, Arr.comp_add _ ((F.map_on ..).par (F.map_on ..))]
  comp hv hw hs ht := by
    rw [← Arr.comp_assoc, hr.natural hv hw ht, Arr.comp_assoc, hf.map_comp hu (hD hv) (hD hw) hs ht]

variable [T.Laws]

theorem reach_cofinal (hf : Lex F) (hD : D ⊆ F.dom)
    (hc : Cofinal F.supp D) : Reach F D where
  toAct := hf.toAct
  sub := hD
  descend {P} base step v hv := by
    obtain ⟨w,hw,-,h⟩ := hc v (hf.width hv)
    refine hf.toDomain.walk_down hv (hD hw) h (base w hw) ?_
    intro u hu d hon hs
    obtain ⟨s,t,p⟩ := T.exists_pencil hs
    exact step u hu d s t ⟨p, fun hw => hf.toDomain.add_step hw hon hs,
      fun hw => hf.lexAt hw hon hs p⟩

theorem hom_exists (hf : F.Act) (hg : Lex G) (hr : F.HomOn G r D)
    (hD : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    ∃ b, F.Hom G b ∧ Set.EqOn b r D := by
  have h := reach_cofinal hg (fun _ hw => (hD hw).2) hc
  have ex : ∀ u ∈ F.dom ∩ G.dom, ∃ a, Arr.On a (F.obj u) (G.obj u) ∧
      ∀ v ∈ D, ∀ f ∈ T.H (v-u), (G.map u v f).comp a = (r v).comp (F.map u v f) := by
    intro u hu
    obtain ⟨x,hx,e⟩ := h.extend (hom_cone hf hr (fun _ hw => (hD hw).1) hu.1)
    exact ⟨_,hx.on hu.2 (T.one_at u),fun _ hv _ hf' =>
      (hx.one hu.2 (h.sub hv) hf').trans (e.eq hv hf')⟩
  let : Nonempty C.Arr := ⟨r 0⟩
  choose! b hb hb' using ex
  refine ⟨b,⟨hb _,?_⟩,?_⟩
  · intro u v s hu hv hs
    refine h.detect hv.2 ((G.map_on ..).comp (hb u hu)) ((hb v hv).comp (F.map_on ..)) ?_
    intro w hw t ht
    rw [← Arr.comp_assoc, hg.map_comp hu.2 hv.2 (h.sub hw) hs ht,
      hb' u hu _ hw _ (T.comp_mem ht hs), ← Arr.comp_assoc, hb' v hv _ hw _ ht,
      Arr.comp_assoc, hf.map_comp hu.1 hv.1 (hD hw).1 hs ht]
  · intro u hu
    have e := hb' u (hD hu) u hu 1 (T.one_at u)
    rwa [hg.map_one (h.sub hu), Arr.id_comp (hb u (hD hu)).tgt,
      hf.map_one (hD hu).1, Arr.comp_id (hr.on hu).src] at e

theorem HomOn.extend (ha : F.HomOn G r D) (hF : F.Act) (hG : Lex G)
    (hD : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    F.Hom G (F.extend G r D) ∧ Set.EqOn (F.extend G r D) r D := by
  have h := hom_exists hF hG ha hD hc
  rw [Pen.extend, dite_eq_left h]
  exact h.choose_spec

theorem Hom.eq_of_cofinal {a b : HMat ℕ → C.Arr} (ha : F.Hom G a) (hb : F.Hom G b)
    (hG : Lex G) (hD : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) (he : Set.EqOn a b D) :
    Set.EqOn a b (F.dom ∩ G.dom) := by
  intro u hu
  refine (reach_cofinal hG (fun _ hw => (hD hw).2) hc).detect hu.2 (ha.on hu) (hb.on hu) ?_
  intro v hv s hs
  rw [ha.natural hu (hD hv) hs, hb.natural hu (hD hv) hs, he hv]

end Conjectures.Bsd.TowerUnified.Pen

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM C07/B/VMark and Pencil. -/

noncomputable section
namespace Conjectures.Bsd.S3V6MaskExtend
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

open PenExt (dpDom pdDom)
open SeedEcTower.HMat (diagId)

variable {y z : Finset ℕ} {A C D : HMat ℕ}

theorem dp_cofinal (s : Finset ℕ) : Pen.Cofinal s (dpDom s) := by
  intro u hu
  obtain ⟨q,hq,le⟩ := Pen.bound_diag hu.on
  have w := (HMat.Width.diagId s).rat_smul q
  refine ⟨_, ⟨w, (HMat.posDefOn_diagId s).rat_smul hq, ?_⟩, w, le⟩
  intro i j hij
  rw [← Rat.cast_smul_eq_qsmul ℝ, HMat.mat_smul, SeedEcTower.QMat.smul_apply,
    HMat.mat_diagId, SeedEcTower.QMat.diagId_apply, ite_eq_right (fun h => hij h.2), smul_zero]

theorem diagonal (ha : A ∈ dpDom y) : A.Diagonal := fun i j => ha.2.2 i j

theorem dp_add (hd : Disjoint y z) (ha : A ∈ dpDom y) (hc : C ∈ dpDom z) :
    A+C ∈ dpDom (y ∪ z) := by
  have h := S3V5C07ProdAct.pd_add hd (A := A) (C := C) ⟨ha.1,ha.2.1⟩ ⟨hc.1,hc.2.1⟩
  exact ⟨h.1, h.2, fun _ _ hij => ((diagonal ha).add (diagonal hc)) hij⟩

theorem diagOn_eq (s : Finset ℕ) (d : ℕ → ℝ) :
    diagOn s d = HMat.diagOn s d := by
  have ht : (HMat.diagOn s d).Diagonal := by
    intro i j hij
    rw [HMat.diagOn_apply, ite_eq_right (fun h => hij h.2)]
  symm
  refine (ht.eq_sum (HMat.on_diagOn s d)).trans (Finset.sum_congr rfl ?_)
  intro i hi
  rw [HMat.diagonal_diagOn, ite_eq_left hi]

theorem dp_piece (h : D ∈ dpDom z) (sub : y ⊆ z) : diagOn y D.diagonal ∈ dpDom y := by
  refine ⟨HMat.Width.sum ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨q,hq⟩ := h.1.allowed.rat_diagonal i
    rw [← hq, Rat.cast_smul_eq_qsmul ℝ]
    exact ((HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul _
  · rw [diagOn_eq]
    exact HMat.posDefOn_diagOn.mpr fun i hi => h.2.1.diagonal_pos (sub hi)
  · intro i j e
    rw [diagOn_eq, HMat.diagOn_apply, ite_eq_right (fun he => e he.2)]

theorem dp_split (hd : Disjoint y z) (h : D ∈ dpDom (y ∪ z)) :
    ∃ A ∈ dpDom y, ∃ C ∈ dpDom z, D = A+C := by
  refine ⟨_, dp_piece h Finset.subset_union_left, _, dp_piece h Finset.subset_union_right, ?_⟩
  exact ((diagonal h).eq_sum h.1.on).trans (Finset.sum_union hd)

theorem left_piece (hd : Disjoint y z) (ha : A ∈ dpDom y) (hc : C ∈ dpDom z) :
    diagOn y (A+C).diagonal = A := by
  refine Eq.trans ?_ ((diagonal ha).eq_sum ha.1.on).symm
  apply Finset.sum_congr rfl
  intro i hi
  rw [HMat.diagonal_add, hc.1.on.diagonal_eq_zero
    (Finset.disjoint_left.mp hd hi), add_zero]

theorem splitDP_add {α : Sort*} (x : HMat ℕ → HMat ℕ → α) (hd : Disjoint y z)
    (ha : A ∈ dpDom y) (hc : C ∈ dpDom z) : splitDP y z x (A+C) = x A C := by
  unfold splitDP
  rw [left_piece hd ha hc, add_comm A C, left_piece hd.symm hc ha]

end Conjectures.Bsd.S3V6MaskExtend

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM C07/B/VMark and Pencil. -/

noncomputable section
namespace Conjectures.Bsd.S3V6MaskExtend
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory SlotV)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

open RadcomMegaC07C08.CohExt (horiz marker nmarker rVertexStrict)
open S3V5C07ProdAct (lower_pd pen_par shortMap)
open ClosureC07KernelAux (arr_addT arr_compT arr_idT)
open PenExt (dpDom pdDom)
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {y z : Finset ℕ} {B : Box} {w : ℝ} {m : Set (Z G)}

omit [T.CoreBridge] [Coords W] in
theorem generic_ex {H : Pen T W.C} (h : PenExt.Ex H) : PenExt.Ex (H.push W.η) := by
  have e {u d s t} (hu : u ∈ H.dom) (hd : d.On H.supp) (hs : d.Step) (hp : T.Pencil d s t) :
      PenExt.ExAt (H.push W.η) u d s t :=
    S3V5C07ProdAct.Functor.push_short W.η (shortMap W.η
      ⟨(h.lexAt hu hd hs hp).exact, (h.lexAt hu hd hs hp).mono, h.epi hu hd hs hp⟩)
  exact
    { toDomain := h.toDomain
      map_one := fun hu => (congrArg W.η.arr (h.map_one hu)).trans (arr_idT _ _)
      map_add := fun hu hv hs ht =>
        (congrArg W.η.arr (h.map_add hu hv hs ht)).trans (arr_addT _ (pen_par ..))
      map_comp := fun hu hv hw hs ht =>
        (arr_compT W.η (by rw [Pen.tgt_map, Pen.src_map])).symm.trans
          (congrArg W.η.arr (h.map_comp hu hv hw hs ht))
      lexAt := fun hu hd hs hp => ⟨(e hu hd hs hp).mono, (e hu hd hs hp).toExact⟩
      epi := fun hu hd hs hp => (e hu hd hs hp).epi }

end Conjectures.Bsd.S3V6MaskExtend

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM/C07/B/Move/Calibrate and C07/B/Joint/Theory.
   The two positive diagonal factors are evaluated before applying the generic functor. -/

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 SeedC03.Sheet SeedC04 RadcomMegaC07C08 RadcomC06Faithful
open SeedEcTower (Tower)
open TowerUnified (Pen)
open RadcomMegaC07C08.CohExt (rVertexStrict marker nmarker)
open ClosureC07KernelAux (arr_addT arr_compT arr_idT mul_add_arr)

open SpineP677
open RadcomMegaC07C08.CohExt (rActOb horiz mark)
open ClosureC07KernelAux (arr_mulT ob_mulT)

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {h : SeedEcTower.Color} {v : VMark T h W P}
  {y z : Finset ℕ}

open S3V5C07ProdAct (slot)

theorem split_obj {B w} (hv : v.Actions y)
    (p : PenExt.Product (slot v z B w) (v.vertical B w) (marker W T z))
    {A C} (ha : A ∈ PenExt.dpDom y) (hc : C ∈ PenExt.dpDom z) :
    ((slot v z B w).push W.η).obj (A+C) =
      ((v.vertical B w).push W.η).obj A * W.η.ob (horiz W T.E C) := by
  have ha' : A ∈ v.V.dom := by rw [hv.pd_dom]; exact ⟨ha.1,ha.2.1⟩
  have hc' : C ∈ (marker W T z).dom := ⟨hc.1,hc.2.1⟩
  exact (congrArg W.η.ob (p.obj ha' hc')).trans (ob_mulT W.η _ _)

theorem split_map {B w} (hv : v.Actions y)
    (p : PenExt.Product (slot v z B w) (v.vertical B w) (marker W T z))
    {A A' C C' s t} (ha : A ∈ PenExt.dpDom y) (ha' : A' ∈ PenExt.dpDom y)
    (hc : C ∈ PenExt.dpDom z) (hc' : C' ∈ PenExt.dpDom z)
    (hs : s ∈ T.H (A'-A)) (ht : t ∈ T.H (C'-C)) :
    ((slot v z B w).push W.η).map (A+C) (A'+C') (s*t) =
      ((v.vertical B w).push W.η).map A A' s * W.η.arr (mark W T C C' t) := by
  have l {u} (hu : u ∈ PenExt.dpDom y) : u ∈ v.V.dom := by rw [hv.pd_dom]; exact ⟨hu.1,hu.2.1⟩
  have r {u} (hu : u ∈ PenExt.dpDom z) : u ∈ (marker W T z).dom := ⟨hu.1,hu.2.1⟩
  exact (congrArg W.η.arr (p.map (l ha) (l ha') (r hc) (r hc') hs ht)).trans (arr_mulT W.η _ _)

end Conjectures.Bsd.S3CleanFront

end

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open S3V5C07ProdAct (slot)
open MeasureTheory
open scoped BigOperators Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

section JointCuts
variable {T : SeedEcTower.Tower} [T.CoreBridge] {h : SeedEcTower.Color}
  {W : Coh} [Coords W] {P : GoodSet} [RRegular W P]

/-- Close a cut on the generic slot from positive diagonal widths (VMark/Cuts). -/
def ker (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (x : SeedEcTower.HMat ℕ → SeedEcTower.HMat ℕ → W.G.Cut) :
    SeedEcTower.HMat ℕ → W.G.Cut :=
  PenExt.closeCut ((slot v z B w).push W.η) (PenExt.dpDom (v.y ∪ z)) (splitDP v.y z x)

def eventKer (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event) :
    SeedEcTower.HMat ℕ → W.G.Cut :=
  ker v z B w fun A C => ((v.loom A C).net B w).event B m e

/-- Slot pencil on the event tail (VMark/Cuts). -/
abbrev eventSlot (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event) :
    TowerUnified.Pen T W.C :=
  PenExt.restrictDom (slot v z B w) (e.tail (v.y ∪ z) B m)

/-- Event intersected with a further piece (VMark/Cuts). -/
abbrev eventQOn (v : VMark T h W P) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Cones.Pairing (curveDyadic (h.curve T.E))) (e : Cones.Event)
    (x : SeedEcTower.HMat ℕ → W.G.Cut) : TowerUnified.Pen T W.G :=
  PenExt.quot ((eventSlot v z B w m e).push W.η) (fun D => eventKer v z B w m e D ⊔ x D)

end JointCuts

end Conjectures.Bsd.S3CleanFront

end

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

open MeasureTheory SeedC08
open scoped Quaternion
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {y z : Finset ℕ} {B : Box} {w : ℝ} {m : Set (Z G)}

open PenExt (dpDom)
open RadcomMegaC07C08.CohExt (horiz)

open S3V5C07ProdAct (slot)
open S3V6MaskExtend (dp_add splitDP_add)

abbrev gen (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ) :=
  (slot v.toVMark z B w).push W.η

/- VMark/Mask 22-30. Only the initial values use the diagonal pieces. -/
def mask (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ) (m : Set (Z G)) :
    HMat ℕ → W.G.Arr :=
  let F := gen v z B w
  let a := splitDP v.y z fun A C =>
    v.proj A B w m * (W.η.ob (horiz W T.E C)).id
  F.extend F a (dpDom (v.y ∪ z))

def maskKer (v : PhaseV T W P G) (z : Finset ℕ) (B : Box) (w : ℝ)
    (m : Set (Z G)) (D : HMat ℕ) : W.G.Cut :=
  (mask v z B w m D).ker

theorem mask_dp : Set.EqOn (mask v z B w m) (v.mask z B w m) (dpDom (v.y ∪ z)) :=
  Pen.extend_eqOn (gen v z B w) _ (v.mask z B w m) _

theorem maskKer_dp : Set.EqOn (maskKer v z B w m) (v.maskKer z B w m) (dpDom (v.y ∪ z)) :=
  fun _ h => congrArg Arr.ker (mask_dp h)

theorem dp {A C : HMat ℕ} (hd : Disjoint v.y z) (ha : A ∈ dpDom v.y) (hc : C ∈ dpDom z) :
    mask v z B w m (A+C) = v.proj A B w m * (W.η.ob (horiz W T.E C)).id :=
  (mask_dp (dp_add hd ha hc)).trans (splitDP_add _ hd ha hc)

abbrev calQ (v : PhaseV T W P G) (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G)) :
    Pen T W.G :=
  eventQOn v.toVMark {j} B w (Cones.Pairing.one i j) (Cones.Event.coneConst {i} e l)
    (maskKer v {j} B w m)

abbrev calGram (v : PhaseV T W P G) (Y : Tests T (cohN W)) (B : Box) (w : ℝ)
    (i j : ℕ) (e l : ℝ) (m : Set (Z G)) (A : HMat ℕ) : HMat ℕ :=
  S3CleanProduct.gram (calQ v B w i j e l m) (fun S => (Y S).push (cohNuEta W)) Ob.rk A

structure Calibration (v : PhaseV T W P G) (Y : Tests T (cohN W))
    (ys : Finset ℕ) (c : ℝ) : Prop where
  cross {B i j e l A m} (p : PhaseV.CalPair ys B i j e l A) (hm : MeasurableSet m) (w : ℝ) :
    calGram v Y B w i j e l m A i j =
      (c * ∏ k ∈ ys.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece m).hypo,
          Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ)) ∂v.intensity.μ

end Conjectures.Bsd.S3CleanFront

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM C07/B/Masks/Action 47-120, VMark/SplitDP and Pencil/HomBox. -/

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

open RadcomMegaC07C08.CohExt (horiz marker nmarker rGv)
open S3V5C07ProdAct (pen_par slot)
open S3V6MaskExtend (Actions dp_split dp_cofinal splitDP_add generic_ex)
open PenExt (dpDom pdDom)

theorem mul_comm_sq {C : Sheet} [C.Tensor] {X Y U V : C.Ob} {p q f g : C.Arr}
    (hp : p.On X X) (hq : q.On Y Y)
    (hf : f.On X Y) (hg : g.On U V) (e : q.comp f = f.comp p) :
    (f*g).comp (p * U.id) = (q * V.id).comp (f*g) := by
  rw [← Tensor.comp_mul_comp (hp.tgt.trans hf.src.symm) hg.src.symm,
    ← Tensor.comp_mul_comp (hf.tgt.trans hq.src.symm) hg.tgt,
    Arr.comp_id hg.src, Arr.id_comp hg.tgt, e]

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {y z : Finset ℕ} {B : Box} {w : ℝ} {m : Set (Z G)}

omit [T.CoreBridge] in
theorem vertical_obj (hv : v.Actions y) {A} (ha : A ∈ dpDom y) (B w) :
    ((v.vertical B w).push W.η).obj A =
      PacketRFExt.gS v.q ((TowerUnified.HMatEquiv ℕ).symm A) B w :=
  congrArg (rGv W P (.slot B w)).ob (hv.obj ha)

variable [T.Laws]

set_option maxHeartbeats 1000000 in
theorem on_diagonals (hv : v.Actions y) (masks : v.Masks y) (hd : Disjoint y z)
    (pd : PenExt.PD (slot v.toVMark z B w) (y ∪ z))
    (p : PenExt.Product (slot v.toVMark z B w) (v.vertical B w) (marker W T z))
    (hm : MeasurableSet m) :
    (gen v z B w).HomOn (gen v z B w)
      (splitDP y z fun A C => v.proj A B w m * (W.η.ob (horiz W T.E C)).id)
      (dpDom (y ∪ z)) := by
  let F := gen v z B w
  let a := fun A C => v.proj A B w m * (W.η.ob (horiz W T.E C)).id
  have mem {D} (h : D ∈ dpDom (y ∪ z)) : D ∈ F.dom := by
    change D ∈ (slot v.toVMark z B w).dom
    rw [pd.dom]
    exact ⟨h.1,h.2.1⟩
  constructor
  · intro D h
    obtain ⟨A,ha,C,hc,rfl⟩ := dp_split hd h
    rw [splitDP_add _ hd ha hc, split_obj hv p ha hc, vertical_obj hv ha]
    exact EvalReduction.Core.KdLocal.pair_on (v.proj_on ..) ⟨rfl,rfl⟩
  intro D D' x h h' hx
  obtain ⟨A,ha,C,hc,rfl⟩ := dp_split hd h
  obtain ⟨A',ha',C',hc',rfl⟩ := dp_split hd h'
  rw [splitDP_add _ hd ha hc, splitDP_add _ hd ha' hc']
  change (F.map _ _ x).comp (a A C) = (a A' C').comp (F.map _ _ x)
  have act : F.Act := (generic_ex pd.toEx).toAct
  rw [add_sub_add_comm] at hx
  induction x, hx using T.kunneth_induction (ha'.1.sub ha.1) (hc'.1.sub hc.1) hd with
  | add x t hx ht ih ih' =>
    rw [← add_sub_add_comm] at hx ht
    rw [act.map_add (mem h) (mem h') hx ht, Arr.add_comp (pen_par ..) _,
      Arr.comp_add _ (pen_par ..), ih, ih']
  | mul s t hs ht =>
    rw [show F.map (A+C) (A'+C') (s*t) = _ from split_map hv p ha ha' hc hc' hs ht]
    have hf := ((v.vertical B w).push W.η).map_on A A' s
    rw [vertical_obj hv ha, vertical_obj hv ha'] at hf
    exact mul_comm_sq (v.proj_on ..) (v.proj_on ..) hf
      (((marker W T z).push W.η).map_on C C' t) (masks.proj_map ha ha' hs B w hm)

theorem extension (hv : Actions v.toVMark y) (masks : v.Masks y) (hd : Disjoint y z)
    (pd : PenExt.PD (slot v.toVMark z B w) (y ∪ z))
    (p : PenExt.Product (slot v.toVMark z B w) (v.vertical B w) (marker W T z))
    (hm : MeasurableSet m) :
    (gen v z B w).Hom (gen v z B w) (mask v z B w m) ∧
    Set.EqOn (mask v z B w m)
      (splitDP y z fun A C => v.proj A B w m * (W.η.ob (horiz W T.E C)).id)
      (dpDom (y ∪ z)) := by
  rw [mask, show v.y = y from hv.pd_supp]
  have e := generic_ex pd.toEx
  apply (on_diagonals hv.toActions masks hd pd p hm).extend e.toAct e.toLex
  · rw [Set.inter_self]
    change dpDom (y ∪ z) ⊆ (slot v.toVMark z B w).dom
    rw [pd.dom]
    exact fun _ h => ⟨h.1,h.2.1⟩
  · change Pen.Cofinal (slot v.toVMark z B w).supp _
    rw [pd.supp]
    exact dp_cofinal _

theorem hom (hv : Actions v.toVMark y) (masks : v.Masks y) (hd : Disjoint y z)
    (pd : PenExt.PD (slot v.toVMark z B w) (y ∪ z))
    (p : PenExt.Product (slot v.toVMark z B w) (v.vertical B w) (marker W T z))
    (hm : MeasurableSet m) :
    (gen v z B w).HomOn (gen v z B w) (mask v z B w m) (slot v.toVMark z B w).dom := by
  have h := (extension hv masks hd pd p hm).1
  rw [Pen.Hom, Set.inter_self] at h
  exact h

end Conjectures.Bsd.S3CleanFront

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM Pencil products and C07/B/VMark event quotients. -/

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

section
variable {T : Tower} {C : Sheet} {F H : Pen T C}

theorem prod_eq [C.Tensor] (hs : F.supp = H.supp) (hd : F.dom = H.dom)
    (ho : Set.EqOn F.obj H.obj F.dom)
    (hm : ∀ u ∈ F.dom, ∀ v ∈ F.dom, ∀ s ∈ T.H (v-u), F.map u v s = H.map u v s)
    (K : Pen T C) : S3CleanProduct.prod F K = S3CleanProduct.prod H K := by
  apply congrArg S3V5C07ProdAct.up
  unfold S3CleanProduct.box
  rw [← hs, ← hd]
  let slices (L J : Pen T C) := S3V5C07ProdAct.Slices J F.dom K.dom
    (fun v => PenExt.tensR L (K.obj v)) (fun u => S3CleanProduct.tensL K (L.obj u))
  have same : slices F = slices H := by
    funext J
    apply propext
    constructor
    · intro a
      refine ⟨a.mem,?_,?_,?_,?_⟩
      · intro u v hu hv
        exact (a.obj_left hu hv).trans (congrArg (· * K.obj v) (ho hu))
      · intro u v hu hv
        exact (a.obj_right hu hv).trans (congrArg (· * K.obj v) (ho hu))
      · intro u u' v s hu hu' hv h
        exact (a.map_left hu hu' hv h).trans (congrArg (· * (K.obj v).id) (hm u hu u' hu' s h))
      · intro u v v' s hu hv hv' h
        exact (a.map_right hu hv hv' h).trans
          (congrArg (fun X : C.Ob => X.id * K.map v v' s) (ho hu))
    · intro a
      refine ⟨a.mem,?_,?_,?_,?_⟩
      · intro u v hu hv
        exact (a.obj_left hu hv).trans (congrArg (· * K.obj v) (ho hu).symm)
      · intro u v hu hv
        exact (a.obj_right hu hv).trans (congrArg (· * K.obj v) (ho hu).symm)
      · intro u u' v s hu hu' hv h
        exact (a.map_left hu hu' hv h).trans (congrArg (· * (K.obj v).id) (hm u hu u' hu' s h).symm)
      · intro u v v' s hu hv hv' h
        exact (a.map_right hu hv hv' h).trans
          (congrArg (fun X : C.Ob => X.id * K.map v v' s) (ho hu).symm)
  let assembled (p : Pen T C → Prop) :=
    letI : Nonempty (Pen T C) := ⟨F⟩
    let B := Classical.epsilon fun J : Pen T C =>
      J.supp = F.supp ∪ K.supp ∧ J.dom = PenExt.boxDom F.dom K.dom ∧ J.Act ∧ p J
    { B with supp := F.supp ∪ K.supp, dom := PenExt.boxDom F.dom K.dom }
  exact congrArg assembled same

theorem gram_local [C.Tensor] [C.Coker] {x y : HMat ℕ → C.Cut}
    (h : Set.EqOn x y F.dom) (Y : Tests T C) (ν : C.Ob → ℝ) (A : HMat ℕ) :
    S3CleanProduct.gram (PenExt.quot F x) Y ν A = S3CleanProduct.gram (PenExt.quot F y) Y ν A := by
  have hsys : S3CleanProduct.extSys (PenExt.quot F x) Y ν = S3CleanProduct.extSys (PenExt.quot F y) Y ν := by
    funext S
    apply congrArg (fun J => PenExt.ep J ν)
    apply prod_eq (F := PenExt.quot F x) (H := PenExt.quot F y) rfl rfl
    · intro u hu
      change (F.obj u).quot (x u) = (F.obj u).quot (y u)
      rw [h hu]
    · intro u hu v hv s _
      change u ∈ F.dom at hu
      change v ∈ F.dom at hv
      let q (U V : C.Cut) :=
        letI : Nonempty C.Arr := ⟨((F.obj u).quot U).zero ((F.obj v).quot V)⟩
        let g := Classical.epsilon fun g : C.Arr =>
          g.On ((F.obj u).quot U) ((F.obj v).quot V) ∧
            g.comp ((F.obj u).proj U) = ((F.obj v).proj V).comp (F.map u v s)
        letI := Classical.propDecidable (g.On ((F.obj u).quot U) ((F.obj v).quot V))
        if g.On ((F.obj u).quot U) ((F.obj v).quot V) then g
        else ((F.obj u).quot U).zero ((F.obj v).quot V)
      exact congrArg₂ q (h hu) (h hv)
  rw [S3CleanProduct.gram, S3CleanProduct.gram, hsys]
  rfl
end

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {y z : Finset ℕ} {B : Box} {w : ℝ} {m : Set (Z G)}

theorem event_pd {i j : ℕ} {e l : ℝ} :
    (calQ v B w i j e l m).dom ⊆ PenExt.pdDom (v.y ∪ {j}) := by
  rintro D ⟨hw, A, ⟨ha,_⟩, hl⟩
  exact ⟨hw, ha.2.1.of_le hl⟩

end Conjectures.Bsd.S3CleanFront

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM C07/B/VMark and Pencil. -/

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

open RadcomMegaC07C08.CohExt (marker horiz)
open PenExt (pdDom dpDom)
open S3V5C07ProdAct (slot)
open S3V6MaskExtend (Actions dp_split dp_cofinal generic_ex)

theorem hom_comp {U : Tower} {C : Sheet} {F H J : Pen U C} {D : Set (HMat ℕ)}
    {a b : HMat ℕ → C.Arr} (h : F.HomOn H a D) (k : H.HomOn J b D) :
    F.HomOn J (fun u => (b u).comp (a u)) D where
  on hu := (k.on hu).comp (h.on hu)
  natural hu hv hs := by
    rw [← Arr.comp_assoc,k.natural hu hv hs,Arr.comp_assoc,h.natural hu hv hs,← Arr.comp_assoc]

variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {y z : Finset ℕ} {B : Box} {w : ℝ} {m : Set (Z G)}

variable [T.Laws]
  (hv : Actions v.toVMark y) (masks : v.Masks y) (hd : Disjoint y z)
  (pd : PenExt.PD (slot v.toVMark z B w) (y ∪ z))
  (prod : PenExt.Product (slot v.toVMark z B w) (v.vertical B w) (marker W T z))

include pd in
theorem propagate {a b : HMat ℕ → W.G.Arr}
    (h : (gen v z B w).HomOn (gen v z B w) a (slot v.toVMark z B w).dom)
    (k : (gen v z B w).HomOn (gen v z B w) b (slot v.toVMark z B w).dom)
    (eq : Set.EqOn a b (dpDom (y ∪ z))) :
    Set.EqOn a b (slot v.toVMark z B w).dom := by
  have cv {r : HMat ℕ → W.G.Arr} (t : (gen v z B w).HomOn (gen v z B w) r
      (slot v.toVMark z B w).dom) : (gen v z B w).Hom (gen v z B w) r := by
    rw [Pen.Hom, Set.inter_self]
    exact t
  have sub : dpDom (y ∪ z) ⊆ (gen v z B w).dom := by
    change dpDom (y ∪ z) ⊆ (slot v.toVMark z B w).dom
    rw [pd.dom]
    exact fun _ h => ⟨h.1,h.2.1⟩
  have co : Pen.Cofinal (gen v z B w).supp (dpDom (y ∪ z)) := by
    change Pen.Cofinal (slot v.toVMark z B w).supp _
    rw [pd.supp]
    exact dp_cofinal _
  have e := (cv h).eq_of_cofinal (cv k) (generic_ex pd.toEx).toLex
    (Set.subset_inter sub sub) co eq
  exact fun _ hu => e ⟨hu,hu⟩

include hv masks hd pd prod

theorem mask_inter {n : Set (Z G)} (hm : MeasurableSet m) (hn : MeasurableSet n) :
    Set.EqOn (mask v z B w (m ∩ n))
      (fun u => (mask v z B w m u).comp (mask v z B w n u)) (slot v.toVMark z B w).dom := by
  apply propagate pd (hom hv masks hd pd prod (hm.inter hn))
    (hom_comp (hom hv masks hd pd prod hn) (hom hv masks hd pd prod hm))
  intro D h
  obtain ⟨A,ha,C,hc,rfl⟩ := dp_split hd h
  have d : Disjoint v.y z := by rw [show v.y = y from hv.pd_supp]; exact hd
  have ha' : A ∈ dpDom v.y := by rw [show v.y = y from hv.pd_supp]; exact ha
  have e : v.proj A B w (m ∩ n) = (v.proj A B w m).comp (v.proj A B w n) :=
    (masks.phase ha).proj_inter B w hm hn
  dsimp only
  rw [dp d ha' hc,dp d ha' hc,dp d ha' hc,e,
    ← Tensor.comp_mul_comp ((v.proj_on A B w n).tgt.trans (v.proj_on A B w m).src.symm) rfl,
    Arr.id_comp (show (W.η.ob (horiz W T.E C)).id.tgt = W.η.ob (horiz W T.E C) from rfl)]

theorem mask_projector {D : HMat ℕ} (hm : MeasurableSet m)
    (hD : D ∈ (slot v.toVMark z B w).dom) :
    (mask v z B w m D).On ((gen v z B w).obj D) ((gen v z B w).obj D) ∧
    (mask v z B w m D).comp (mask v z B w m D) = mask v z B w m D ∧
    maskKer v z B w m D ≤ ((gen v z B w).obj D).full := by
  have on := (hom hv masks hd pd prod hm).on hD
  refine ⟨on,?_,?_⟩
  · exact ((mask_inter hv masks hd pd prod hm hm hD).symm.trans
      (congrArg (fun S => mask v z B w S D) (Set.inter_self m)))
  · rw [maskKer,← on.src]
    exact Arr.ker_le_full _

omit hv masks hd pd prod in
theorem no_foreign_event {i j : ℕ} {e l : ℝ}
    (h : Actions v.toVMark y) (hs : v.Masks y) (hdj : Disjoint y {j})
    (hpd : PenExt.PD (slot v.toVMark {j} B w) (y ∪ {j}))
    (hp : PenExt.Product (slot v.toVMark {j} B w) (v.vertical B w) (marker W T {j}))
    (hm : MeasurableSet m) :
    ¬ ∃ D ∈ (calQ v B w i j e l m).dom,
      (mask v {j} B w m D).src ≠ (gen v {j} B w).obj D := by
  rintro ⟨D,hD,ne⟩
  have mem : D ∈ (slot v.toVMark {j} B w).dom := by
    rw [hpd.dom,← show v.y = y from h.pd_supp]
    exact event_pd hD
  exact ne (mask_projector h hs hdj hpd hp hm mem).1.src

end Conjectures.Bsd.S3CleanFront

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM C07/D/Primed, C07/D/Stage and Hub/Spine. -/

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

open S3V6MaskExtend (Actions)
variable [EvalTheory]
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {y z : Finset ℕ} {B : Box} {w : ℝ} {m : Set (Z G)}

structure PhaseVPrimed (v : PhaseV T W P G) (ys : Finset ℕ) (K : ℝ)
    (R : Rotation (W.evalBase P) G) (Y : Tests T (cohN W)) : Prop
    extends PhaseVValidFixed v ys 1 K, v.Masks ys, Calibration v Y ys 1 where
  act : v.V.Act
  ready : ∀ ⦃A : HMat ℕ⦄, hmatDP A ys → (v.phase A).Ready R

theorem PhaseVPrimed.actions {K : ℝ} {R : Rotation (W.evalBase P) G} {Y : Tests T (cohN W)}
    (h : PhaseVPrimed v y K R Y) : Actions v.toVMark y := ⟨h.toActions,h.act⟩

structure AllDet (Y : Tests T (cohN W)) (K : ℝ) (R : Rotation (W.evalBase P) G) : Prop where
  good : TestsExt.Good Y
  primed ⦃ys : Finset ℕ⦄ : PhaseV.Axes ys → ∃ v : PhaseV T W P G, PhaseVPrimed v ys K R Y

def BuildService : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : Tests T (cohN W)} {K : ℝ},
    C07InputFixed P Y K →
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
      G.Full ∧ R.Haar ∧ R.Trace (curveTr T.E) ∧ F.Ready R ∧ F.fam.ρ = 1 ∧ AllDet Y K R

end Conjectures.Bsd.S3CleanFront

end

/- SPDX-License-Identifier: Apache-2.0
   openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
   RADCOM C07/D/StageProof and Join/Part15. Adapted from V5Stage.build_of_seeds. -/

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677

open P709Front (diagDP diagRat diagDet isRF full_of_trace finishService upgradeService)
open TowerUnified (HMatEquiv)
variable [EvalTheory]

def SeedFamily {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
    {P : GoodSet} [RRegular W P] {G : QGroup} (Y : Tests T (cohN W))
    (K : ℝ) (R : Rotation (W.evalBase P) G) : Prop :=
  ∀ ⦃ys : Finset ℕ⦄, PhaseV.Axes ys → ∃ v : PhaseV T W P G,
    PhaseVValidFixed v ys 1 K ∧ v.V.Act ∧ v.Masks ys ∧ Calibration v Y ys 1 ∧
    ∀ ⦃A⦄, hmatDP A ys → (v.phase A).Seeded R

def SeedRotations : Prop :=
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [RRegular W P] {Y : Tests T (cohN W)} {K : ℝ},
    C07InputFixed P Y K →
    ∃ (G : QGroup) (R : Rotation (W.evalBase P) G),
      R.Trace (curveTr T.E) ∧
        (∀ H : QGroup, (∀ p ω, (R.h p ω : Quaternion ℝ) ∈ H) → G ≤ H) ∧
        SeedFamily Y K R

theorem build_of_seeds (h : SeedRotations) : BuildService := by
  intro T _ _ _ W _ _ _ _ _ _ P _ Y K inp
  obtain ⟨G,R,tr,minimal,all⟩ := h inp
  let : RadcomSt.FinishService := finishService
  let : RadcomMegaC04C06.UpgradeService := upgradeService
  let s : Finset ℕ := {4}
  have hs : PhaseV.Axes s := ⟨by simp [s], by simp [s]⟩
  obtain ⟨v,hv,_,_,_,seed⟩ := all hs
  have haar := RadcomSt.FinishService.haar (seed (diagDP s)) (isRF v _) tr minimal
  have ready : (v.phase (HMat.diagId s)).Ready R :=
    ⟨RadcomMegaC04C06.UpgradeService.prefull (seed (diagDP s)) haar,isRF v _⟩
  refine ⟨G,R,_,full_of_trace (T := T) haar tr,haar,tr,ready,?_,inp.good,?_⟩
  · change (rf W (v.q.X ((HMatEquiv ℕ).symm (HMat.diagId s)))).ρ = 1
    rw [← TowerUnified.hmatEquiv_diagId, Equiv.symm_apply_apply]
    refine ((rpack W P).rho _).symm.trans ((hv.full.wall.2.2 (diagRat s)).trans ?_)
    rw [diagDet,one_mul]
  · intro ys hy
    obtain ⟨u,hu,ha,hm,hc,hseed⟩ := all hy
    exact ⟨u,hu,hm,hc,ha,fun {A} hA =>
      ⟨RadcomMegaC04C06.UpgradeService.prefull (hseed hA) haar,isRF u A⟩⟩

end Conjectures.Bsd.S3CleanFront

end

noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SpineP677
open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular)
open RadcomC08Spine (HasTapes rotor)
open RadcomMegaC07C08 (Coords cohN curveTr)
def ForRooms (goal : ∀ (T : Tower) [T.Bridge], GoodSet → ℕ → Prop) : Prop :=
  ∀ [EvalTheory] [UPTheory] (T : Tower) [T.Laws] [T.Levels] [T.Bridge] (a : ℕ), 0 < a →
    ∀ (W : Coh) [Coords W] [W.Dense] [W.Trimmed] [Monster W] [W.TorComplete] [W.Scaled]
      (P : GoodSet) [RRegular W P] (Y : TowerUnified.Tests T (cohN W)) (K : ℝ),
      Book2Keep.Bookable2 W → (∃ d, SeedC04.Sep.CatSep d (cohN W)) → C07InputFixed P Y K →
      ∀ (G : QGroup) (R : Rotation (W.evalBase P) G) (F : PhaseRF W P G),
        G.Full → R.Haar → R.Trace (curveTr T.E) → F.Ready R → F.fam.ρ = 1 →
        AllDet Y K R → HasTapes (rotor R) →
        ∀ r : C10.Room W G a, r.Φ = (rotor R).action → r.Good → goal T P a

end Conjectures.Bsd.S3CleanFront

end

/- The measured moment can be computed with any natural extension. Only
   equality on the positive diagonal is needed to identify its entire
   event quotient Gram matrix. -/
noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh Sheet KB)
open SeedC04 (GoodSet Box EvalTheory)
open SeedC03.Sheet SeedC07 RadcomC06Faithful RadcomMegaC07C08
open SeedEcTower (Tower HMat)
open TowerUnified (Pen Tests)
open SpineP677 MeasureTheory SeedC08
open scoped Quaternion
open RadcomMegaC07C08.CohExt (marker)
open S3V5C07ProdAct (slot marker_slot)
open S3V6MaskExtend (Actions)
open PenExt (dpDom)
variable {T : Tower} [T.CoreBridge] {W : Coh} [Coords W]
  {P : GoodSet} [RRegular W P] {G : QGroup} {v : PhaseV T W P G}
  {Y : Tests T (cohN W)} {y : Finset ℕ} {c : ℝ}

def gramWith (v : PhaseV T W P G) (Y : Tests T (cohN W)) (B : Box) (w : ℝ)
    (i j : ℕ) (e l : ℝ) (b : HMat ℕ → W.G.Arr) (A : HMat ℕ) : HMat ℕ :=
  S3CleanProduct.gram
    (eventQOn v.toVMark {j} B w (Cones.Pairing.one i j) (Cones.Event.coneConst {i} e l)
      (fun D => (b D).ker))
    (fun S => (Y S).push (cohNuEta W)) Ob.rk A

def Readout (v : PhaseV T W P G) (Y : Tests T (cohN W)) (y : Finset ℕ) (c : ℝ) : Prop :=
  ∀ ⦃B i j e l A m⦄, PhaseV.CalPair y B i j e l A → MeasurableSet m → ∀ w : ℝ,
    ∃ b : HMat ℕ → W.G.Arr,
      (gen v {j} B w).Hom (gen v {j} B w) b ∧
      Set.EqOn b (v.mask {j} B w m) (dpDom (y ∪ {j})) ∧
      gramWith v Y B w i j e l b A i j =
        (c * ∏ k ∈ y.erase i, A.diagonal k) •
          ∫ x in (B.profile.piece m).hypo,
            Trials.D e l (x.1.t, x.2) • (Real.exp (x.1.t / 2) • (x.1.g : ℍ)) ∂v.intensity.μ

variable [T.Laws]

theorem gram_unique {B w i j e l A m}
    (hv : Actions v.toVMark y) (hs : v.Masks y) (hd : Disjoint y {j})
    (pd : PenExt.PD (slot v.toVMark {j} B w) (y ∪ {j}))
    (p : PenExt.Product (slot v.toVMark {j} B w) (v.vertical B w) (marker W T {j}))
    (hm : MeasurableSet m) {b : HMat ℕ → W.G.Arr}
    (hb : (gen v {j} B w).Hom (gen v {j} B w) b)
    (he : Set.EqOn b (v.mask {j} B w m) (dpDom (y ∪ {j}))) :
    calGram v Y B w i j e l m A = gramWith v Y B w i j e l b A := by
  rw [Pen.Hom,Set.inter_self] at hb
  have eq := propagate pd (hom hv hs hd pd p hm) hb (by
    intro D h
    exact (mask_dp (by rw [show v.y = y from hv.pd_supp]; exact h)).trans (he h).symm)
  apply gram_local
  intro D h
  have mem : D ∈ (slot v.toVMark {j} B w).dom := by
    rw [pd.dom, ← show v.y = y from hv.pd_supp]
    exact event_pd (v := v) (m := m) (B := B) (w := w) (i := i) (j := j) (e := e) (l := l) h
  exact congrArg (_ ⊔ ·) (congrArg Arr.ker (eq mem))

theorem readout_iff (hv : Actions v.toVMark y) (hs : v.Masks y)
    (mh : ∀ j : ℕ, j ∉ y → j % 8 = 0 →
      PenExt.PD (marker W T {j}) {j} ∧
      ∀ ⦃u⦄, u ∈ (marker W T {j}).dom → W.Neutral ((marker W T {j}).obj u)) :
    Readout v Y y c ↔ Calibration v Y y c := by
  constructor
  · intro h
    constructor
    intro B i j e l A m a hm w
    have hd : Disjoint y {j} := Finset.disjoint_singleton_right.mpr a.fresh
    obtain ⟨mp,mn⟩ := mh j a.fresh a.mod
    obtain ⟨pd,p⟩ := marker_slot hv.toActions hv.act hd mp mn B w
    obtain ⟨b,hb,he,r⟩ := h a hm w
    rw [gram_unique hv hs hd pd p hm hb he]
    exact r
  · intro h B i j e l A m a hm w
    have hd : Disjoint y {j} := Finset.disjoint_singleton_right.mpr a.fresh
    obtain ⟨mp,mn⟩ := mh j a.fresh a.mod
    obtain ⟨pd,p⟩ := marker_slot hv.toActions hv.act hd mp mn B w
    refine ⟨mask v {j} B w m,(extension hv hs hd pd p hm).1,?_,h.cross a hm w⟩
    rw [← show v.y = y from hv.pd_supp]
    exact mask_dp

/- An alternative seed input. The witnesses b need only be given separately
   for the individual cross entries. They cannot change the measured Gram. -/
def ReadoutSeeds [EvalTheory] : Prop :=
  ∀ {U : Tower} [U.Laws] [U.Levels] [U.Bridge]
    {D : Coh} [Coords D] [D.Dense] [D.Trimmed] [Monster D] [D.TorComplete] [D.Scaled]
    {Ps : GoodSet} [RRegular D Ps] {Zs : Tests U (cohN D)} {K : ℝ},
    C07InputFixed Ps Zs K →
    ∃ (H : QGroup) (R : Rotation (D.evalBase Ps) H),
      R.Trace (curveTr U.E) ∧
      (∀ L : QGroup, (∀ p ω, (R.h p ω : Quaternion ℝ) ∈ L) → H ≤ L) ∧
      ∀ ⦃ys : Finset ℕ⦄, PhaseV.Axes ys → ∃ u : PhaseV U D Ps H,
        PhaseVValidFixed u ys 1 K ∧ u.V.Act ∧ u.Masks ys ∧
        (∀ j : ℕ, j ∉ ys → j % 8 = 0 →
          PenExt.PD (marker D U {j}) {j} ∧
          ∀ ⦃x⦄, x ∈ (marker D U {j}).dom → D.Neutral ((marker D U {j}).obj x)) ∧
        Readout u Zs ys 1 ∧ ∀ ⦃A⦄, hmatDP A ys → (u.phase A).Seeded R

theorem seedsOfReadout [EvalTheory] (seeds : ReadoutSeeds) : SeedRotations := by
  intro U _ _ _ D _ _ _ _ _ _ Ps _ Zs K h
  obtain ⟨H,R,tr,small,all⟩ := seeds h
  refine ⟨H,R,tr,small,?_⟩
  intro ys hy
  obtain ⟨u,hv,ha,hm,mh,read,seed⟩ := all hy
  exact ⟨u,hv,ha,hm,(readout_iff ⟨hv.toActions,ha⟩ hm mh).mp read,seed⟩

end Conjectures.Bsd.S3CleanFront
end

/- The room is built for the same common prime set and the same rotation
   as the calibrated family. The supported rows use one gauge throughout. -/
noncomputable section
namespace Conjectures.Bsd.S3CleanFront
open SeedC03 (Coh)
open SeedC03.Sheet (UPTheory)
open SeedC04 (EvalTheory GoodSet)
open SeedC07 (QGroup Rotation PhaseRF)
open SeedEcTower (Tower)
open RadcomC06Faithful (Monster RRegular)
open RadcomC08Spine (HasTapes rotor PhasePriceTheory)
open RadcomMegaC07C08 (Coords cohN curveTr PriceTheory)
open SpineP677
open LowerDirectFasttrack

theorem rankOfBuild (supply : P709Front.CommonSupply)
    (build : @BuildService P709Front.evaluation)
    (rooms : RoomTask) (trace : TraceTask)
    (job : ForRooms S3RowGauge.localData) : RankLowerIndependentRationalProp := by
  let : EvalTheory := P709Front.evaluation
  let : UPTheory := SeedC03.Sheet.upTheory
  let : PhasePriceTheory := P709Front.phasePrices
  let : PriceTheory := P709Front.prices
  have src : PhaseSupply := P709Front.supply_iff.mpr (P709Front.common_iff.mpr supply)
  apply S3VerbatimGauge.rankOfRows
  intro T laws levels bridge a ha ord
  obtain ⟨W,dc,dense,trim,monster,tor,sc,P,reg,Y,K,book,sep,input⟩ := src T
  obtain ⟨G,R,F,full,haar,tr,ready,unit,primed⟩ := build input
  obtain ⟨coll,energy,liftRoom⟩ := @rooms inferInstance inferInstance
  have ramp := rampOfOrder trace (E := T.E) ord
  obtain ⟨tapes,packet⟩ := packetOfPhase P709Front.rotors energy ramp full tr ready
  let : (rotor R).Law := P709Front.rotors haar
  obtain ⟨r,same,good⟩ := liftRoom full (rotor R) ha packet
  obtain ⟨pr,D,co,tc,scaled,rc,h,M,⟨sat,bk,lin,k,ml,ll,me,aux,cp⟩,plan⟩ :=
    @job inferInstance inferInstance T laws levels bridge a ha W dc dense trim monster tor sc P reg
      Y K book sep input G R F full haar tr ready unit primed tapes r same good
  have cfg := P709.finalOfInput input ha sat bk lin
  obtain ⟨L,ok,mark,s⟩ := S3RowGauge.paste plan
  have j := S3RowGauge.buildAt L cfg pr k ml ll me aux cp ok mark
  exact ⟨P,D,co,_,_,j,s⟩

theorem rankOfSeeds (supply : P709Front.CommonSupply)
    (seeds : @SeedRotations P709Front.evaluation)
    (rooms : RoomTask) (trace : TraceTask)
    (job : ForRooms S3RowGauge.localData) : RankLowerIndependentRationalProp :=
  rankOfBuild supply (@build_of_seeds P709Front.evaluation seeds) rooms trace job

theorem rankOfReadout (supply : P709Front.CommonSupply)
    (seeds : @ReadoutSeeds P709Front.evaluation)
    (rooms : RoomTask) (trace : TraceTask)
    (job : ForRooms S3RowGauge.localData) :
    Conjectures.Bsd.LowerDirectFasttrack.RankLowerIndependentRationalProp :=
  rankOfSeeds supply (@seedsOfReadout P709Front.evaluation seeds) rooms trace job

end Conjectures.Bsd.S3CleanFront
end
