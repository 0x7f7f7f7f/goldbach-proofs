import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.DupPoints
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.WebLimit

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- HW.G.SplitRep -/
noncomputable section FromHWGSplitRep

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A B C T U : F} {W : Web F}

structure SplitRep (x : W (F.box C (F.box A T))) (a : web W (F.box C A)) : Prop where
  rep : Rep (W.act (F.inv (F.assoc C A T)) x) a

lemma Rep.split {x : W (F.box (F.box C A) T)} {a : web W (F.box C A)} (hx : Rep x a) :
    SplitRep (W.act (F.assoc C A T) x) a :=
  ⟨by rwa [Web.inv_act]⟩

-- Put the tape next to A either before or after padding. Both routes
-- have the same source, including the new zero in p.rest.
private lemma Pad.run_inv_assoc (p : Pad T U) (x : W (F.box C (F.box A T))) :
    p.run (W.act (F.inv (F.assoc C A T)) x) =
      W.act (F.inv (F.assoc C A U)) ((p.after A).run x) := by
  simp only [Pad.run, Pad.flow, Pad.after, Route.ten_act_left, ← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

namespace SplitRep
variable {x y : W (F.box C (F.box A T))} {a b : web W (F.box C A)}
variable (hx : SplitRep x a) (hy : SplitRep y b)

private lemma of_rep_eq {z : W (F.box (F.box C A) T)} (hz : Rep z a)
    (e : W.act (F.inv (F.assoc C A T)) x = z) : SplitRep x a := by
  constructor
  rw [e]
  exact hz

include hx

include hy in
lemma eq (e : x = y) : a = b :=
  hx.rep.eq hy.rep (by rw [e])

include hy in
lemma dist : dist a b = dist x y :=
  (hx.rep.dist hy.rep).trans (W.dist_act ..)

lemma act {D : F} (g : F.Gate C D) (h : F.Gate A B) :
    SplitRep (W.act (F.par g (F.par h (F.id T))) x) ((web W).act (F.par g h) a) := by
  refine of_rep_eq (hx.rep.act (F.par g h)) ?_
  simp only [← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

lemma ten {z : W (F.box B U)} {c : web W B} (hz : Rep z c) :
    SplitRep
      (W.act (F.par (F.id C) (F.shuffle A T B U))
        (W.act (F.assoc C (F.box A T) (F.box B U)) (W.ten x z)))
      ((web W).act (F.assoc C A B) ((web W).ten a c)) := by
  refine of_rep_eq ((hx.rep.ten hz).act (F.assoc C A B)) ?_
  simp only [weave, Route.ten_act_left, ← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

lemma run (p : Pad T U) :
    (p.after A).run x = W.act (F.assoc C A U) (view a U) := by
  rw [← hx.rep.run p, Pad.run_inv_assoc p x, Web.act_inv]

variable [Rich F] [Lat W]

include hy in
lemma inf : SplitRep (x ⊓ y) (a ⊓ b) :=
  ⟨by rw [Lat.act_inf]; exact hx.rep.inf hy.rep⟩

include hy in
lemma sup : SplitRep (x ⊔ y) (a ⊔ b) :=
  ⟨by rw [Lat.act_sup]; exact hx.rep.sup hy.rep⟩

lemma shift (s) : SplitRep (shift x s) (shift a s) :=
  ⟨by rw [Lat.act_shift]; exact hx.rep.shift s⟩

end SplitRep

lemma split_read {x : W (F.box C (F.box A T))} {f : ∀ U, W (F.box C (F.box A U))}
    (h : ∀ U (p : Pad T U), (p.after A).run x = f U) :
    SplitRep x (read fun U => W.act (F.inv (F.assoc C A U)) (f U)) := by
  refine ⟨rep_read fun U p => ?_⟩
  rw [← h U p]
  exact Pad.run_inv_assoc p x

variable [Copies F]

lemma write_all {ω : F.Ω} {I : Slots} (p : F.L (F.copy I) ω → Prop) :
    (∀ x, p x) ↔ ∀ i, p (F.write I ω i) :=
  (F.write I ω).forall_congr_right.symm

lemma SplitRep.ctrl (I : Slots) {x : W (F.box (F.copy I) (F.box A T))}
    {a : web W (F.box (F.copy I) A)} (hx : SplitRep x a) (g : I → F.Gate A B) :
    SplitRep (W.act (F.ctrl I (fun i => F.par (g i) (F.id T))) x)
      ((web W).act (F.ctrl I g) a) := by
  refine SplitRep.of_rep_eq (hx.rep.act (F.ctrl I g)) ?_
  simp only [← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack, write_all]

variable [Lat W] [Blocks W]

lemma payload (I : Slots) (g : F.Gate A B) (x : I → W A) :
    W.act (F.par (F.id (F.copy I)) g) (stack I x) = stack I (fun i => W.act g (x i)) := by
  have e : F.par (F.id (F.copy I)) g = F.ctrl I (fun _ => g) := by
    apply F.faithful
    simp [Frame.forall_pack, write_all]
  rw [e, Blocks.ctrl_stack]

lemma Pad.run_stack (p : Pad A B) (I : Slots) (x : I → W A) :
    p.run (stack I x) = stack I (fun i => p.flow (x i)) := by
  simp only [Pad.run_eq, Blocks.stack_ten, payload, Pad.flow]

lemma Pad.run_mix (p : Pad A B) (I : Slots) (g : I.GLQ) (x : W (F.box (F.copy I) A)) :
    p.run (mix I g x) = mix I g (p.run x) := by
  rw [Pad.run_eq, Pad.run_eq, Blocks.mix_act, Blocks.mix_ten]

instance : BlockData (web W) where
  stack I {A} a :=
    read fun T => W.act (F.inv (F.assoc (F.copy I) A T)) (stack I (fun i => view (a i) T))
  mix I {A} g a :=
    read fun T => W.act (F.inv (F.assoc (F.copy I) A T))
      (mix I g (W.act (F.assoc (F.copy I) A T) (view a T)))

lemma st (I : Slots) {x : I → W (F.box A T)} {a : I → web W A}
    (hx : ∀ i, Rep (x i) (a i)) :
    SplitRep (stack I x) (stack I a) := by
  refine split_read (f := fun U => stack I (fun i => view (a i) U)) ?_
  intro U p
  rw [Pad.run_stack]
  exact stack_congr I fun i => (hx i).run p

-- Keep the same tape outside all K rows. This identity also transports
-- a window stack, where the inner rows need not be stacks themselves.
lemma split_rows (K I : Slots) {x : K → W (F.box (F.copy I) (F.box A T))}
    {a : K → web W (F.box (F.copy I) A)} (h : ∀ k, SplitRep (x k) (a k)) :
    SplitRep (W.act (F.rowsFuse (F.box A T) K I) (stack K x))
      ((web W).act (F.rowsFuse A K I) (stack K a)) := by
  refine SplitRep.of_rep_eq ((st K fun k => (h k).rep).rep.act (F.rowsFuse A K I)) ?_
  rw [← payload K (F.inv (F.assoc (F.copy I) A T)) x]
  simp only [Frame.rowsFuse, ← Web.act_seq]
  apply Route.act_of_eval
  simp [Frame.forall_pack]

lemma SplitRep.mix (I : Slots) {x : W (F.box (F.copy I) (F.box A T))}
    {a : web W (F.box (F.copy I) A)} (hx : SplitRep x a) (g : I.GLQ) :
    SplitRep (mix I g x) (mix I g a) := by
  refine split_read (f := fun U => G.mix I g (W.act (F.assoc (F.copy I) A U) (view a U))) ?_
  intro U p
  rw [Pad.run_mix, hx.run p]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGSplitRep

/- HW.G.DupBlocks -/
noncomputable section FromHWGDupBlocks

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Dup
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A T : F} {W : Web F}

lemma many₂ {ι : Type*} [Finite ι] (a b : ι → web W A) :
    ∃ (T : F) (x y : ι → W ((Frame.box _ A T))),
      (∀ i, Rep (x i) (a i)) ∧ (∀ i, Rep (y i) (b i)) := by
  obtain ⟨_, h, k⟩ := ((ev_all a).and (ev_all b)).exists
  exact ⟨_, _, _, h, k⟩

variable [Copies F] [Lat W] [Blocks W]
open Blocks

section
variable {a b : web W A} {x y : W ((Frame.box _ A T))}

private lemma st_only (I : Slots) (i : I) (hx : Rep x a) (hy : Rep y b) :
    SplitRep (stack I (I.only i x y)) (stack I (I.only i a b)) := by
  refine st I fun j => ?_
  unfold Slots.only
  split
  · exact hx
  · exact hy

private lemma plus (hx : Rep x a) (hy : Rep y b) :
    SplitRep ((pairStack x y)) ((pairStack a b)) := by
  refine st _ fun j => ?_
  cases j
  · exact hx
  · exact hy

private lemma sh (hx : Rep x a) (hy : Rep y b) :
    SplitRep (shear x y) (shear a b) :=
  (plus hx hy).mix _ _
end

private lemma fuse (I J : Slots) (a : I → J → web W A) :
    (web W).act (F.rowsFuse A I J) (stack I (fun i => stack J (a i))) =
      stack (I.prod J) (fun ij => a ij.1 ij.2) := by
  obtain ⟨T, h⟩ := (eventually_all.mpr fun i => ev_all (a i)).exists
  let x := fun (i : I) (j : J) => view (a i j) T
  have rows (i : I) : SplitRep (stack J (x i)) (stack J (a i)) := st J (h i)
  exact (split_rows I J rows).eq (st (I.prod J) fun ij => h ij.1 ij.2)
    (Blocks.fuse_stack I J x)

instance [Rich F] : Blocks (web W) where
  stack_inf I _ a b := by
    obtain ⟨_, _, _, h, k⟩ := many₂ a b
    exact (st I fun i => (h i).inf (k i)).eq ((st I h).inf (st I k)) (stack_inf ..)
  stack_sup I _ a b := by
    obtain ⟨_, _, _, h, k⟩ := many₂ a b
    exact (st I fun i => (h i).sup (k i)).eq ((st I h).sup (st I k)) (stack_sup ..)
  stack_shift I _ a s := by
    obtain ⟨_, _, h⟩ := many a
    exact (st I fun i => (h i).shift s).eq ((st I h).shift s) (stack_shift ..)
  dist_stack I _ a b := by
    obtain ⟨_, x, y, h, k⟩ := many₂ a b
    simp_rw [(st I h).dist (st I k), fun i => (h i).dist (k i)]
    exact dist_stack I x y
  stack_const I _ a := by
    obtain ⟨T, x, h⟩ := one a
    apply (st I fun _ => h).rep.eq (h.ten_O (F.copy I))
    rw [Blocks.stack_const]
  stack_ten I _ _ a b := by
    obtain ⟨_, _, h⟩ := many a
    obtain ⟨_, _, k⟩ := one b
    apply ((st I h).ten k).eq (st I fun i => (h i).ten k)
    simp only [Blocks.stack_ten, payload, weave]
  ctrl_stack I _ _ g a := by
    obtain ⟨T, x, h⟩ := many a
    exact ((st I h).ctrl I g).eq (st I fun i => (h i).act (g i))
      (Blocks.ctrl_stack I (fun i => F.par (g i) (F.id T)) x)
  perm_stack I J {A} e a := by
    obtain ⟨T, x, h⟩ := many a
    refine ((st I h).act (F.perm I J e) (F.id A)).eq (st J fun j => h (e.symm j)) ?_
    rw [Frame.par_id A T, Blocks.perm_stack]
  fuse_stack I J _ a := fuse I J a
  mix_id I _ a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.split.mix I (.refl ..)).eq h.split (Blocks.mix_id I _)
  mix_trans I _ g k a := by
    obtain ⟨T, x, h⟩ := one a
    exact (h.split.mix I (g.trans k)).eq ((h.split.mix I g).mix I k) (Blocks.mix_trans I g k _)
  mix_inf I _ g a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((h.split.inf i.split).mix I g).eq
      ((h.split.mix I g).inf (i.split.mix I g)) (mix_inf ..)
  mix_shift I _ g a s := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.split.shift s).mix I g).eq ((h.split.mix I g).shift s) (mix_shift ..)
  dist_mix I _ g a b := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    rw [(h.split.mix I g).dist (i.split.mix I g), h.split.dist i.split, dist_mix]
  mix_act I _ _ g e a := by
    obtain ⟨T, x, h⟩ := one a
    exact ((h.split.act (F.id (F.copy I)) e).mix I g).eq
      ((h.split.mix I g).act (F.id (F.copy I)) e)
      (Blocks.mix_act I g (F.par e (F.id T)) _)
  mix_ten I _ _ g a z0 := by
    obtain ⟨T, x, h⟩ := one a
    obtain ⟨_, _, k⟩ := one z0
    apply ((h.split.ten k).mix I g).eq ((h.split.mix I g).ten k)
    rw [Blocks.mix_act, Blocks.mix_ten]
  mix_const I _ g a := by
    obtain ⟨T, x, h⟩ := one a
    exact ((st I fun _ => h).mix I g).eq (st I fun _ => h) (mix_const ..)
  mix_only I _ g j k hg a b le := by
    obtain ⟨T, x, y, h, i⟩ := two a b
    exact ((st_only I j h i).mix I g).eq (st_only I k h i)
      (mix_only I g j k hg x y ((i.le h).mp le))
  shear_elim a b c d h1 h2 h3 h4 := by
    obtain ⟨T, x, y, z, w, h, i, j, m⟩ := four a b c d
    obtain ⟨p, q⟩ := shear_elim x y z w ((j.le h).mp h1) ((j.le i).mp h2)
      ((h.le m).mp h3) ((i.le m).mp h4)
    exact ⟨((sh h i).inf (plus m j)).eq (plus (h.inf i) j) p,
      ((sh h i).sup (plus m j)).eq (plus m (h.sup i)) q⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Dup

end
end
end FromHWGDupBlocks

/- HW.G.Amplify -/
noncomputable section FromHWGAmplify

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL
open Filter

namespace Ultra

variable {ι : Type 1} (U : Ultrafilter ι)

section
open Dup

-- Spell out the order used by Rich.bound. The underlying registers of
-- frame U F are functions, and a pad here is a single gate over the ultrafilter.
lemma pad_ae {F : ι → Frame} {S T : frame U F} (h : ∀ᶠ i in U, S i ≤ T i) :
    Nonempty (Pad (F := frame U F) S T) := by
  classical
  change ∀ᶠ i in U, Nonempty (Pad (S i) (T i)) at h
  let X : frame U F := fun i =>
    if hi : Nonempty (Pad (S i) (T i)) then (Classical.choice hi).rest else (F i).unit
  let p : Patch U := ⟨fun i => Nonempty (Pad (S i) (T i)), h⟩
  refine ⟨⟨X, gate (U := U) (F := F) (A := (frame U F).box S X) (B := T) p ?_⟩⟩
  intro i hi
  change Nonempty (Pad (S i) (T i)) at hi
  change (F i).Gate ((F i).box (S i) (X i)) (T i)
  dsimp only [X]
  rw [dite_eq_left hi]
  exact (Classical.choice hi).via

instance [Free U] {F : ι → Frame} : Rich (frame U F) where
  bound S := by
    obtain ⟨n, hn⟩ := Free.exists_tendsto (U := U)
    have b (i : ι) : ∃ T, ∀ k ≤ n i, S k i ≤ T := by
      obtain ⟨T, h⟩ := ((Set.finite_Iic (n i)).image (fun k => S k i)).bddAbove
      exact ⟨T, fun k hk => h ⟨k, hk, rfl⟩⟩
    choose T h using b
    refine ⟨T, fun k => pad_ae U (F := F) (S := S k) (T := T) ?_⟩
    exact (hn.eventually (eventually_ge_atTop k)).mono fun i hi => h i k hi

end
end Ultra

def Ultra.standard : Ultrafilter (ULift.{1} ℕ) :=
  Ultrafilter.of (Filter.map ULift.up atTop)

lemma Ultra.down : Tendsto (ULift.down : ULift.{1} ℕ → ℕ) standard atTop :=
  Tendsto.mono_left (by simp [Tendsto, map_map, Function.comp_def]) (Ultrafilter.of_le _)

instance : Free Ultra.standard := ⟨⟨_, Ultra.down⟩⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGAmplify

/- C02.Window.Corner -/
noncomputable section FromC02WindowCorner

noncomputable section

namespace Conjectures.Bsd.BookModel.C02.Cell

open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA

variable {Pt : Slots → Type*} {c : Cell Pt} [∀ I, Lattice (Pt I)]
  {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma supported (I : Slots) (i : I) (B : Submodule ℚ (I → V))
    (h : B ≤ rect I (I.only i ⊤ ⊥)) :
    ∃ M : Submodule ℚ V, B = rect I (I.only i M ⊥) := by
  let M : Submodule ℚ V := B.map (LinearMap.proj i)
  refine ⟨M, ?_⟩
  have outside (x : I → V) (hx : x ∈ B) (j : I) (hne : j ≠ i) : x j = 0 := by
    simpa [Slots.only, hne] using mem_rect.mp (h hx) j
  ext x
  rw [mem_rect]
  constructor
  · intro hx j
    unfold Slots.only
    split
    · subst j; exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · exact (Submodule.mem_bot ..).mpr (outside x hx j ‹_›)
  intro hx
  obtain ⟨y, hy, eq⟩ := Submodule.mem_map.mp
    (show x i ∈ M from by simpa [Slots.only] using hx i)
  have : y = x := by
    funext j
    by_cases e : j = i
    · subst j; exact eq
    · rw [outside y hy j e]
      symm
      simpa [Slots.only, e] using hx j
  exact this ▸ hy

private lemma tile {lo hi : ∀ I, Pt I} (d : c.Cover lo hi V)
    (I : Slots) (i : I) {x : Pt I} {M : Submodule ℚ V}
    (hx : d.rel x (rect I (I.only i M ⊥))) :
    ∃ y : Pt I, d.rel y (rect I (fun _ => M)) := by
  classical
  have each (j : I) : ∃ y, d.rel y (rect I (I.only j M ⊥)) := by
    let e := Equiv.swap i j
    have t := d.perm I I e hx
    have eq : (fun k => I.only i M ⊥ (e.symm k)) = I.only j M ⊥ := by
      funext k
      simp only [Slots.only, Equiv.symm_apply_eq, show e i = j from Equiv.swap_apply_left ..]
    rw [rect_relabel I I, eq] at t
    exact ⟨_, t⟩
  let pat (s : Finset I) (k : I) := if k ∈ s then M else ⊥
  have many (s) : ∃ y, d.rel y (rect I (pat s)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨lo I, by simpa [pat, rect_bot] using d.bot I⟩
    | @insert j s fresh ih =>
      obtain ⟨y, hy⟩ := each j
      obtain ⟨z, hz⟩ := ih
      have e : pat (insert j s) = fun k => I.only j M ⊥ k ⊔ pat s k := by
        funext k
        by_cases ek : k = j <;> simp [Slots.only, pat, ek, fresh]
      rw [e, rect_sup]
      exact ⟨_, d.sup hy hz⟩
  simpa [pat] using many Finset.univ

private theorem Win.flooring {X : Type*} {pack : ∀ I : Slots, (I → X) → Pt I}
    {lo hi : X} (h : c.Win (basedEnd pack lo) (basedEnd pack hi))
    (hb : c.Based pack)
    (I : Slots) (i : I) (x : Pt I)
    (hl : basedEnd pack lo I ≤ x) (hu : x ≤ pack I (I.only i hi lo)) :
    ∃ y : Pt I, basedEnd pack lo I ≤ y ∧ y ≤ basedEnd pack hi I ∧
      x = y ⊓ pack I (I.only i hi lo) ∧
      c.perm (I.prod I) (I.prod I) (Equiv.prodComm ..) (c.stack I I (fun _ => y))
        = c.stack I I (fun _ => y) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := h
  have ax : d.rel (pack I (I.only i hi lo)) (rect I (I.only i ⊤ ⊥)) := by
    refine d.rel_pack hb I fun j => ?_
    unfold Slots.only
    split
    · exact d.ceiling
    · exact d.bottom
  obtain ⟨B, hx⟩ := d.total x hl (hu.trans (d.bounds ax).2)
  have hx' := d.inf hx ax
  obtain ⟨M, e⟩ := supported I i (B ⊓ rect I (I.only i ⊤ ⊥)) inf_le_right
  rw [inf_eq_left.mpr hu, e] at hx'
  obtain ⟨y, hy⟩ := tile d I i hx'
  refine ⟨y, (d.bounds hy).1, (d.bounds hy).2, ?_, ?_⟩
  · refine d.uniq hx' ?_
    have : I.only i M ⊥ = fun j => M ⊓ I.only i ⊤ ⊥ j := by
      funext j; unfold Slots.only; split <;> simp
    rw [this, rect_inf I (fun _ => M)]
    exact d.inf hy ax
  · have t := d.stack I I (fun _ => hy)
    rw [striped_rect] at t
    have t' := d.perm _ (I.prod I) (Equiv.prodComm ..) t
    rw [rect_relabel (I.prod I) (I.prod I)] at t'
    exact d.uniq t' t

end Conjectures.Bsd.BookModel.C02.Cell

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

open AR Dup Conjectures.Bsd.BookModel.C02

variable {F : Frame} [Copies F] {A : F}
  {W : Web F} [Lat W] [Blocks W] [Idempotent W]

private theorem pure_of_tiled (I : Slots) (y : W (F.box (F.copy I) A))
    (htile :
      (W.cell A).perm (I.prod I) (I.prod I) (Equiv.prodComm I I)
        ((W.cell A).stack I I (fun _ => y)) = (W.cell A).stack I I (fun _ => y)) :
    ∃ p : W A, y = stack I (fun _ => p) := by
  let T := F.copy I
  let z : W (F.box A T) := W.act (F.swap T A) y
  suffices Mobile z by
    obtain ⟨p, hp⟩ := Idempotent.pure z this
    refine ⟨p, ?_⟩
    apply (W.act_isometry (F.swap T A)).injective
    rw [Blocks.stack_const, W.act_swap]
    exact hp
  rw [mobile_iff, Pad.run_left, Pad.run_right]
  let g := F.assoc A T T
  let u := W.act g (W.ten z (0 : W T))
  let exchange := F.par (F.id A) (F.swap T T)
  change u = W.act exchange u
  -- In the fused register the outer row comes from the added tape.
  -- Exchanging the two tapes transposes the two row indices.
  let k := F.seq (F.inv g) (F.seq (F.swap (F.box A T) T)
    (F.seq (F.par (F.id T) (F.swap A T)) (F.rowsFuse A I I)))
  let flip := F.rowsPerm A (I.prod I) (I.prod I) (Equiv.prodComm I I)
  have square : F.seq exchange k = F.seq k flip := by
    apply F.faithful
    dsimp only [exchange, k, flip, g, T, Frame.rowsFuse, Frame.rowsPerm]
    simp [Frame.forall_pack, Dup.write_all]
    intro ω i j
    exact (Copies.eval_perm (F := F) (I.prod I) (I.prod I) (Equiv.prodComm I I) ω (j, i)).symm
  have hcancel : W.act (F.swap A T) z = y := by
    unfold z
    rw [← Frame.inv_swap T A, Web.inv_act]
  have formed : W.act k u = (W.cell A).stack I I (fun _ => y) := by
    change _ = W.act (F.rowsFuse A I I) (stack I (fun _ => y))
    rw [Blocks.stack_const]
    simp only [k, u, Web.act_seq, Web.inv_act, Web.act_swap, Web.act_par, Web.act_id, hcancel]
  apply (W.act_isometry k).injective
  rw [← W.act_seq exchange k u, square, W.act_seq k flip, formed]
  exact htile.symm

theorem Windows.corner (h : W.Windows) : W.Corner := by
  intro A a b hab I i x hl hu
  rw [← stack_anchor I (A := A) a] at hl
  obtain ⟨y, yl, yu, eq, tiling⟩ :=
    Cell.Win.flooring (pack := W.pack A)
      (h (anchor a) (anchor b) (anchor_mono hab)) (W.baseData.based A)
      I i x hl hu
  obtain ⟨p, rfl⟩ := pure_of_tiled I y tiling
  have ap : anchor a ≤ p := (stack_le_iff ..).mp yl i
  have pb : p ≤ anchor b := (stack_le_iff ..).mp yu i
  refine ⟨p, ap, pb, ?_⟩
  change x = stack I (fun _ => p) ⊓ stack I (I.only i (anchor b : W A) (anchor a)) at eq
  rw [eq, ← Blocks.stack_inf]
  apply stack_congr I
  intro j
  unfold Slots.only
  split
  · exact inf_eq_left.mpr pb
  · exact inf_eq_right.mpr ap

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Web

end
end FromC02WindowCorner
