import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Rendering
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Panels
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StageCuts
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StrictPages
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.TrivialCoh

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- Extra.StudioModel -/
noncomputable section FromExtraStudioModel

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.Carpet.Render

open Conjectures.Bsd.SeedC03.HeckeWeil AR G
open Conjectures.Bsd.SeedC03.ShaFiniteness Sheet Conjectures.Bsd.BookModel.C03.Casting Conjectures.Bsd.SeedC02.BookData

variable {U : Studio} {P : Carpet U} {G : Sheet} [G.Tensor] [G.Rectangle] [G.Length]
variable (R : P.Render G)

structure Bead where
  A : U.Obj
  l : R.Link A

namespace Bead
variable {R}

lemma mk_eq {A B : U.Obj} (l : R.Link A) (m : R.Link B) (e : A = B) :
    mk A l = mk B m ↔ R.castLink l e = m := by
  subst B
  simp [Carpet.Render.castLink]

instance : Monoid (Bead R) where
  one := ⟨_, R.one⟩
  mul x y := ⟨_, R.mul x.l y.l⟩
  one_mul x := (mk_eq ..).mpr (R.cast_one_mul x.l)
  mul_one x := (mk_eq ..).mpr (R.cast_mul_one x.l)
  mul_assoc x y z := (mk_eq ..).mpr (R.cast_mul_assoc x.l y.l z.l)

variable (R)

def ob : Bead R →* G.Ob where
  toFun x := R.ob x.l
  map_one' := R.ob_one
  map_mul' x y := R.ob_mul x.l y.l

end Bead

variable {We : Type} {ν : We → ℝ} {D : Drawing P ν} {S : Stage ν} {Z : S.F}

structure Film (s : Series S D Z) where
  X : G.Ob
  rank : X.rk = 1
  L (n : ℕ) : R.Link (s.B n)
  ob (n : ℕ) : R.ob (L n) = X ^ n
  bead_mul (n m k : ℕ) : n + m = k →
    Bead.mk _ (L n) * Bead.mk _ (L m) = Bead.mk _ (L k)

theorem filmExists (s : Series S D Z) : Nonempty (Film R s) := by
  let b : Bead R := ⟨_, R.pick (s.B 1)⟩
  have pow (n : ℕ) : (b ^ n).A = s.B n := by
    induction n with
    | zero =>
      rw [pow_zero, s.one]
      rfl
    | succ n ih =>
      rw [pow_succ]
      exact (congrArg (· * b.A) ih).trans (s.mul _ _ _ rfl)
  let link (n : ℕ) : R.Link (s.B n) := R.castLink (b ^ n).l (pow n)
  have eq (n) : b ^ n = Bead.mk _ (link n) := (Bead.mk_eq _ _ (pow n)).mpr rfl
  let X := Bead.ob R b
  have aligned (n : ℕ) : R.ob (link n) = X ^ n := by
    change Bead.ob R (Bead.mk _ (link n)) = _
    rw [← eq, map_pow]
  refine ⟨X, (R.rk b.l).trans s.rk, link, aligned, fun n m k e => ?_⟩
  rw [← eq, ← eq, ← eq, ← pow_add, e]

namespace Film
variable {R} {s : Series S D Z} (f : Film R s)

lemma glue_arr (n m k) (e : n + m = k) :
    R.arr (R.mul (f.L n) (f.L m)) (f.L k) (U.transport (s.mul n m k e)) =
      (f.X ^ k).id := by
  have h : R.castLink (R.mul (f.L n) (f.L m)) (s.mul n m k e) = (f.L k) :=
    (Bead.mk_eq ..).mp (f.bead_mul n m k e)
  rw [← f.ob k, ← h, R.arr_castLink, R.ob_castLink]

lemma glue_eq (n m k) (e : n + m = k) :
    R.ob (R.mul (f.L n) (f.L m)) = f.X ^ k :=
  (R.src ..).symm.trans (congrArg Arr.src (f.glue_arr n m k e))

lemma intertwine (n m k n' m') (e : n + m = k) (e' : n' + m' = k)
    (a : U.Hom (s.B k) (s.B k)) (b : U.Hom (s.B n * s.B m) (s.B n' * s.B m'))
    (h : U.comp a (U.transport (s.mul _ _ _ e)) = U.comp (U.transport (s.mul _ _ _ e')) b) :
    R.arr (f.L k) (f.L k) a =
      R.arr (R.mul (f.L n) (f.L m)) (R.mul (f.L n') (f.L m')) b := by
  have q := congrArg (R.arr (R.mul (f.L n) (f.L m)) (f.L k)) h
  rw [R.arr_comp (f.L k), R.arr_comp (R.mul (f.L n') (f.L m')),
    f.glue_arr _ _ _ e, f.glue_arr _ _ _ e',
    Arr.comp_id ((R.src ..).trans (f.ob k)),
    Arr.id_comp ((R.tgt ..).trans (f.glue_eq n' m' k e'))] at q
  exact q

def act (n : ℕ) (g : (Frame.Gate _ (powReg Z n) (powReg Z n))) : G.Arr :=
  R.arr (f.L n) (f.L n) ((s.panel n).act g)

lemma act_on (n : ℕ) (g) : (Conjectures.Bsd.SeedC03.Sheet.Arr.On (f.act n g) (f.X ^ n) (f.X ^ n)) := by
  rw [act, ← f.ob n]
  exact R.arr_on ..

lemma act_iso (n : ℕ) (g) : (f.act n g).Iso := by
  unfold act
  apply R.arr_iso (f.L n) (f.L n)
  exact ⟨(s.panel n).act (Frame.inv _ g),
    by simp [← (s.panel n).act_seq, (s.panel n).act_id],
    by simp [← (s.panel n).act_seq, (s.panel n).act_id]⟩

lemma act_id (n : ℕ) : f.act n (S.F.id _) = (f.X ^ n).id := by
  rw [act, (s.panel n).act_id, R.arr_id, f.ob]

lemma act_seq (n : ℕ) (g h : (Frame.Gate _ (powReg Z n) (powReg Z n))) :
    f.act n ((Frame.seq _ g h)) = (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (f.act n h) (f.act n g)) := by
  unfold act
  rw [(s.panel n).act_seq, R.arr_comp (f.L n)]

lemma act_par (n m k : ℕ) (e : n + m = k)
    (g : (Frame.Gate _ (powReg Z n) (powReg Z n))) (h : (Frame.Gate _ (powReg Z m) (powReg Z m))) :
    f.act k ((Frame.seq _ (Frame.inv _ (powGlue Z n m k e)) (Frame.seq _ (Frame.par _ g h) (powGlue Z n m k e)))) =
      f.act n g * f.act m h := by
  unfold act
  rw [← R.arr_tensor]
  exact f.intertwine n m k n m e e _ _ (s.act_par n m k e g h)

lemma act_swap (n m k : ℕ) (e : n + m = k) (e' : m + n = k) :
    f.act k ((Frame.seq _ (Frame.inv _ (powGlue Z n m k e)) (Frame.seq _ (S.F.swap _ _) (powGlue Z m n k e')))) =
      (f.X ^ n).swap (f.X ^ m) := by
  rw [act, ← f.ob n, ← f.ob m, ← R.arr_braid]
  exact f.intertwine n m k m n e e' _ _ (s.act_swap n m k e)

def rawCut (n : ℕ) (x : S.X (powReg Z n)) : G.Cut :=
  R.cut (f.L n) ((s.panel n).raw.cut x)

lemma raw_le (n : ℕ) (x) : f.rawCut n x ≤ (f.X ^ n).full := by
  rw [rawCut, ← f.ob n]
  exact R.cut_le ..

lemma raw_act (n : ℕ) (g : (Frame.Gate _ (powReg Z n) (powReg Z n))) {x : S.X (powReg Z n)}
    (hx : IsInd x) :
    f.rawCut n ((Web.act _ g x)) = (f.act n g).map (f.rawCut n x) := by
  unfold rawCut act
  rw [(s.panel n).raw_act g hx, R.cut_map (f.L n)]

lemma raw_right (n m k : ℕ) (e : n + m = k) {x : S.X (powReg Z n)} (hx : IsInd x) :
    f.rawCut k ((Web.act _ (powGlue Z n m k e) (((Web.ten _ x 0))))) =
      f.rawCut n x * (f.X ^ m).full := by
  unfold rawCut
  rw [s.raw_right n m k e hx, R.cut_map (R.mul (f.L n) (f.L m)),
    f.glue_arr n m k e, Ob.map_id, ← f.glue_eq n m k e, inf_eq_left.mpr ?_,
    R.cut_right, f.ob m]
  exact R.cut_le ..

lemma rank_pow [G.ProductLength] (n : ℕ) : (f.X ^ n).rk = 1 := by
  induction n with
  | zero => rw [pow_zero, Ob.rk_one]
  | succ n ih => rw [pow_succ, Ob.rk_mul, ih, f.rank, mul_one]

variable [RecognitionAPI.{1}] [CutAPI.{1}] [G.Complete] [G.ProductLength]

def label (n : ℕ) {Y : G.Ob} (e : f.X ^ n = Y)
    (u : Obj (S.X (powReg Z n))) : Set.Iic Y.full :=
  ⟨f.rawCut n (ind u), by
    rw [← e]
    exact f.raw_le ..⟩

lemma embed (n : ℕ) {Y : G.Ob} (e : f.X ^ n = Y) : Embed 1 (f.label n e) := by
  have inf_map (u v) : f.label n e (u ⊓ v) = f.label n e u ⊓ f.label n e v := by
    apply Subtype.ext
    change f.rawCut n (ind (u ⊓ v)) = f.rawCut n (ind u) ⊓ f.rawCut n (ind v)
    unfold rawCut
    rw [ind_inf, (s.panel n).raw.cut_inf (isInd_ind _) (isInd_ind _), R.cut_inf]
  exact {
    nonneg := zero_le_one
    top := by
      apply Subtype.ext
      change f.rawCut n (ind (⊤ : Obj (S.X (powReg Z n)))) = Y.full
      rw [ind_top, rawCut, (s.panel n).raw.cut_one, R.cut_top, f.ob, e]
    mono := fun _ _ h => inf_eq_left.mp (by rw [← inf_map, inf_eq_left.mpr h])
    len_eq u := by
      change len (f.rawCut n (ind u)) = _
      rw [rawCut, R.len_cut, (s.panel n).raw.len_cut (isInd_ind _),
        ← R.rk (f.L n), f.ob n, f.rank_pow, len_ind]
    inf := inf_map
  }

lemma read_cut (n : ℕ) {Y : G.Ob} (e : f.X ^ n = Y)
    (x : S.X (powReg Z n)) (t : ℝ) :
    (push (f.label n e) x : Y.Flag).atCut t = f.rawCut n (ind (AR.cut x t)) := by
  rw [F.atCut, (f.embed n e).toPush.cut_push]
  rfl

def realize (n : ℕ) {Y : G.Ob} (e : f.X ^ n = Y)
    (p : Page (Wire n) (S.X (powReg Z n)) (fun x => S.h x = 0))
    {q : Y.Flag → Prop} (ok : ∀ y, q y) : Page (Wire n) Y.Flag q :=
  p.map (push (f.label n e)) (f.embed n e).toPush.push_zero
    (fun x y => by
      apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      rw [(f.embed n e).dist_push_sq, one_mul])
    (fun x y v h => by rw [(f.embed n e).displ_push, ENNReal.ofReal_one, one_smul, h])
    (fun _ _ => ok _)

end Film

def bookOfFilm [RecognitionAPI.{1}] [CutAPI.{1}] {W : Coh} [W.Metric]
    {ρ : P.Render W.G} (b : S.Pages) {s : Series S D b.bit} (f : Film ρ s)
    (i : W.G.Map W.C) [it : i.Total] [isym : i.Sym] [imul : i.StrictMul]
    (eta_ob : ∀ X, W.η.ob (i.ob X) = X)
    (eta_arr : ∀ g, W.η.arr (i.arr g) = g)
    (neutralAll : ∀ A, W.Neutral A)
    (clearAll : ∀ A x, W.BookClear A x) : Conjectures.Bsd.Book2Keep.Book2 W := by
  have pow_ob (n : ℕ) : i.ob (f.X ^ n) = i.ob f.X ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, i.ob_one]
    | succ n ih => rw [pow_succ, i.ob_mulT, ih, pow_succ]
  have aligned (n : ℕ) : f.X ^ n = W.η.ob (i.ob f.X ^ n) := by
    rw [← pow_ob, eta_ob]
  refine {
    bit := i.ob f.X
    neutral := neutralAll _
    rank := by rw [Coh.r, eta_ob, f.rank]
    perm g := i.arr (f.act _ (b.perm g))
    perm_on g := by
      rw [← pow_ob]
      exact i.arr_on (f.act_on _ _)
    perm_iso g := i.iso_arrT (f.act_iso _ _)
    perm_refl n := by rw [b.perm_refl, f.act_id, i.arr_idT, pow_ob]
    perm_trans g h := by
      rw [b.perm_trans, f.act_seq]
      exact i.arr_compT ((f.act_on _ (b.perm g)).tgt.trans (f.act_on _ (b.perm h)).src.symm)
    perm_par e g h := by rw [b.perm_par, f.act_par, i.arr_mulT]
    perm_swap e e' := by rw [b.perm_swap, f.act_swap, i.arr_swapT, pow_ob, pow_ob]
    page n := f.realize n (aligned n) (b.page n) (clearAll _)
    perm_read := ?_
    read_pad := ?_
  }
  · intro n α g v hv t
    simp only [Film.realize, Page.map, Film.read_cut]
    rw [eta_arr, ← f.raw_act _ _ (isInd_ind _), ← ind_cut_act, b.perm_read g hv]
  · intro n m k α e v hv t
    simp only [Film.realize, Page.map, Film.read_cut]
    rw [b.read_pad e hv, ind_cut_act, ind_cut_ten_zero, ← aligned m]
    exact f.raw_right n m k e (isInd_ind _)

end Conjectures.Bsd.SeedC03.Carpet.Render

end
end
end FromExtraStudioModel
