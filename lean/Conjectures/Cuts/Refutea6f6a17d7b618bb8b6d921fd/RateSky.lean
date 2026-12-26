import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.RateRows
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows4
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Replicate

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- Extra.RateSky -/
noncomputable section FromExtraRateSky

noncomputable section

namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil AR G Filter
open scoped Topology

variable {E : Frame} [Copies E] {W : Web E} [Lat W] [Blocks W] {A : E}

lemma ray_mix (K : Slots) (g : K.GLQ) {x : ℝ → W (E.box (E.copy K) A)}
    (hx : IsRay x) : IsRay (fun t => mix K g (x t)) := by
  intro s t hs ht
  rw [Blocks.dist_mix, Blocks.dist_mix]
  exact hx hs ht

lemma ray_stack (K : Slots) (x : K → ℝ → W A) (hx : ∀ i, IsRay (x i)) :
    IsRay (fun t => stack K (fun i => x i t)) :=
  isRay_of_radial fun t _ s hs hst => by
    rw [← stack_chord]
    exact stack_congr K fun i => (hx i).chord_fraction hs hst

namespace Sync

instance skyBlockData : BlockData (sky W) where
  stack K {_} x := ⟨_, ray_stack K _ (fun i => Tits.isRay (x i)), fun _ h => by
    simp only [Tits.nonpos (x _) h, stack_zero]⟩
  mix K {_} g x := ⟨_, ray_mix K g (Tits.isRay x), fun _ h => by
    rw [Tits.nonpos x h, mix_zero]⟩

lemma atTime_stack (t : ℝ) (K : Slots) (x : K → sky W A) :
    atTime t (stack K x) = stack K (fun i => atTime t (x i)) := rfl

lemma atTime_mix (t : ℝ) (K : Slots) (g : K.GLQ) (x : sky W (E.box (E.copy K) A)) :
    atTime t (mix K g x) = mix K g (atTime t x) := rfl

lemma Sees.mix (K : Slots) (g : K.GLQ) {x : ℝ → W (E.box (E.copy K) A)}
    {p : sky W (E.box (E.copy K) A)} (hx : Sees x p) :
    Sees (fun t => G.mix K g (x t)) (G.mix K g p) := by
  change Tendsto (fun t => dist _ (atTime t _) / _) _ _
  simp only [atTime_mix, Blocks.dist_mix]
  exact hx

lemma sees_stack (K : Slots) {x : K → ℝ → W A} {p : K → sky W A}
    (hx : ∀ i, Sees (x i) (p i)) :
    Sees (fun t => stack K (fun i => x i t)) (stack K p) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ha.trans_le (div_nonneg dist_nonneg ht.le)
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_all.mpr
      (fun i => (tendsto_order.mp (hx i)).2 (a / 2) (by linarith))] with t ht h
    exact lt_of_le_of_lt ((div_le_iff₀ ht).mpr
      (dist_stack_le K fun i => (div_le_iff₀ ht).mp (h i).le)) (by linarith)

omit [Copies E] [Blocks W] in
lemma atTime_only (t : ℝ) (K : Slots) (i : K) (x u : sky W A) (j : K) :
    atTime t (K.only i x u j) = K.only i (atTime t x) (atTime t u) j := by
  unfold Slots.only
  split <;> rfl

lemma Sees.pairStack {x y : ℝ → W A} {p q : sky W A}
    (hx : Sees x p) (hy : Sees y q) :
    Sees (fun t => G.pairStack (x t) (y t)) (G.pairStack p q) := by
  unfold G.pairStack
  exact sees_stack .two (x := fun i t => match i with | false => x t | true => y t)
    (fun | false => hx | true => hy)

omit [Copies E] [Blocks W] in
lemma atTime_mono {x y : sky W A} (h : x ≤ y) (t : ℝ) :
    atTime t x ≤ atTime t y := h t

instance skyBlocks : Blocks (sky W) where
  stack_inf K {_} x y := (sees_stack K (fun i => (seen (x i)).inf (seen (y i)))).eq
    ((sees_stack K fun i => seen (x i)).inf (sees_stack K fun i => seen (y i)))
    (fun _ => Blocks.stack_inf ..)
  stack_sup K {_} x y := (sees_stack K (fun i => (seen (x i)).sup (seen (y i)))).eq
    ((sees_stack K fun i => seen (x i)).sup (sees_stack K fun i => seen (y i)))
    (fun _ => Blocks.stack_sup ..)
  stack_shift K {_} x s := sky_ext fun t => by
    rw [atTime_stack, atTime_shift t (stack K x) s, atTime_stack]
    exact (congrArg (stack K) (funext fun i => atTime_shift t (x i) s)).trans
      (Blocks.stack_shift ..)
  dist_stack K {_} x y := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((seen (stack K x)).dist (seen (stack K y))).pow 2)
      ((tendsto_finsetSum _ (fun i _ => ((seen (x i)).dist (seen (y i))).pow 2)).div_const _)
      (.of_forall fun t => ?_)
    simp only [div_pow, atTime_stack, Blocks.dist_stack, ← Finset.sum_div]
    rw [div_right_comm]
  stack_const K {_} x := sky_ext fun t => Blocks.stack_const K (atTime t x)
  stack_ten K {_ _} x y := sky_ext fun t =>
    Blocks.stack_ten K (fun i => atTime t (x i)) (atTime t y)
  ctrl_stack K {_ _} g x := sky_ext fun t =>
    Blocks.ctrl_stack K g (fun i => atTime t (x i))
  perm_stack K L {_} e x := sky_ext fun t =>
    Blocks.perm_stack K L e (fun i => atTime t (x i))
  fuse_stack K L {_} x := sky_ext fun t =>
    Blocks.fuse_stack K L (fun i j => atTime t (x i j))
  mix_id K {_} x := sky_ext fun t => Blocks.mix_id K (atTime t x)
  mix_trans K {_} g h x := sky_ext fun t => Blocks.mix_trans K g h (atTime t x)
  mix_inf K {_} g x y := (((seen x).inf (seen y)).mix K g).eq
    (((seen x).mix K g).inf ((seen y).mix K g)) (fun _ => Blocks.mix_inf ..)
  mix_shift K {_} g x s := sky_ext fun t => by
    rw [atTime_mix, atTime_shift t x s, atTime_shift t (mix K g x) s, atTime_mix, Blocks.mix_shift]
  dist_mix K {_} g x y := dist_transport fun t =>
    Blocks.dist_mix K g (atTime t x) (atTime t y)
  mix_act K {_ _} g e x := sky_ext fun t => Blocks.mix_act K g e (atTime t x)
  mix_ten K {_ _} g x y := sky_ext fun t => Blocks.mix_ten K g (atTime t x) (atTime t y)
  mix_const K {_} g x := sky_ext fun t => Blocks.mix_const K g (atTime t x)
  mix_only K {_} g i j hg x u h := sky_ext fun t => by
    rw [atTime_mix, atTime_stack, atTime_stack,
      funext (atTime_only t K i x u), funext (atTime_only t K j x u)]
    exact Blocks.mix_only K g i j hg _ _ (atTime_mono h t)
  shear_elim x y u v h₁ h₂ h₃ h₄ := by
    have l := ((seen x).pairStack (seen y)).mix .two Slots.boolShear
    have r := (seen v).pairStack (seen u)
    have e (t) := Blocks.shear_elim _ _ _ _ (atTime_mono h₁ t) (atTime_mono h₂ t)
      (atTime_mono h₃ t) (atTime_mono h₄ t)
    exact ⟨(l.inf r).eq (((seen x).inf (seen y)).pairStack (seen u)) (fun t => (e t).1),
      (l.sup r).eq ((seen v).pairStack ((seen x).sup (seen y))) (fun t => (e t).2)⟩

theorem sky_windows (hw : W.Windows) : (sky W).Windows := by
  intro A a b hab
  refine Cell.Win.of_sim (fun t : ℝ =>
    hw (atTime t a) (atTime t b) (atTime_mono hab t)) ?_
  exact {
    rel := fun x y => Sees y x
    total := fun x _ _ => ⟨_, seen x⟩
    uniq := fun hx hy => Heads.unique hx hy
    bot := fun K => sees_stack K fun _ => seen a
    top := fun K => sees_stack K fun _ => seen b
    inf := fun hx hy => hx.inf hy
    sup := fun hx hy => hx.sup hy
    stack := fun K L {_ _} hx => (sees_stack K hx).act (E.rowsFuse A K L)
    perm := fun K L e {_ _} hx => hx.act (E.rowsPerm A K L e)
    mix := fun K g {_ _} hx => hx.mix K g
  }

end Sync
end Conjectures.Bsd.BookModel.C02

namespace Conjectures.Bsd.BookModel.Print.RateRows

open Conjectures.Bsd.SeedC03.HeckeWeil AR G Ent C02.Sync

variable {E : Frame} {W : Web E} [Lat W]

instance skyTight [AllTight W] : AllTight (sky W) where
  tight {A} x := AR.bt_tight (X := Tits (W A)) x

instance skyCenter [TrivialCenter W] : TrivialCenter (sky W) :=
  sky_trivial (W := W) inferInstance

namespace Rays

variable [Copies E] {ρ : Recode (Ent.frame .single) E} (R : Rays W ρ)

def dir (A : E) : sky W A := by
  change Tits (W A)
  refine ⟨fun t => R.v A (max t 0), ?_, ?_⟩
  · refine isRay_of_dist (v := Real.sqrt (R.rate A)) ?_
    intro s t hs ht
    change dist (R.v A (max s 0)) (R.v A (max t 0)) = |s - t| * Real.sqrt (R.rate A)
    rw [max_eq_left hs, max_eq_left ht, R.speed A hs ht, abs_sub_comm t s]
  · intro t ht
    change R.v A (max t 0) = 0
    rw [max_eq_right ht, R.zero]

lemma at_dir (A : E) {t : ℝ} (ht : 0 ≤ t) : atTime t (R.dir A) = R.v A t :=
  congrArg (R.v A) (max_eq_left ht)

lemma dir_neutral (A : E) : len (R.dir A) = 0 := by
  rw [sky_len, R.at_dir A zero_le_one, R.neutral A zero_le_one]

lemma dir_size (A : E) : size (R.dir A) = Real.sqrt (R.rate A) := by
  rw [sky_size, R.at_dir A zero_le_one, size, ← R.zero A, R.speed A zero_le_one le_rfl]
  simp

lemma dir_copy (K : Slots) : R.dir (E.copy K) = 0 := by
  apply size_eq_zero.mp
  rw [R.dir_size, R.copy_rate, Real.sqrt_zero]

lemma dir_act {A B : E} (g : E.Gate A B) :
    (sky W).act g (R.dir A) = R.dir B := by
  apply sky_ext (W := W) (A := B)
  intro t
  rw [atTime_act]
  exact R.act g (le_max_right t 0)

lemma dir_ten (A B : E) :
    (sky W).ten (R.dir A) (R.dir B) = R.dir (E.box A B) := by
  apply sky_ext (W := W) (A := E.box A B)
  intro t
  rw [atTime_ten]
  exact R.ten A B (le_max_right t 0)

lemma dir_ctrl {A B : Reg .single} (f : ∀ i, A i → (B i ≃ B i)) :
    (sky W).act (ρ.map (Gate.ctrl (A := A) (B := B) (C := B) f).up)
        ((sky W).act (ρ.zip A B) ((sky W).ten (R.dir (ρ A)) ((sky W).o (ρ B)))) =
      (sky W).act (ρ.zip A B) ((sky W).ten (R.dir (ρ A)) ((sky W).o (ρ B))) := by
  apply sky_ext (W := W) (A := ρ (Reg.prod A B))
  intro t
  simp only [atTime_act, atTime_ten, atTime_zero]
  exact R.ctrl (A := A) (B := B) f (le_max_right t 0)

variable [TrivialCenter W]

abbrev horizon : Horizon (sky W) where
  D A := rad (R.dir A)
  D_act {A B} g t := by
    change (sky W).act g (dil t (R.dir A)) = dil t (R.dir B)
    rw [G.act_dil, R.dir_act]
  D_ten A B t := by
    change (sky W).ten (dil t (R.dir A)) (dil t (R.dir B)) = dil t (R.dir (E.box A B))
    rw [G.ten_dil, R.dir_ten]
  D_center A t := (TrivialCenter.center (R.dir A) (R.dir_neutral A)).dil t

theorem copy_zero (K : Slots) (t : ℝ) : R.horizon.D (E.copy K) t = 0 := by
  change dil t (R.dir (E.copy K)) = 0
  rw [R.dir_copy, dil_zero]

variable [AllTight W]

abbrev source : PositiveGeo.Source where
  W := (sky W).pull ρ
  d A := R.dir (ρ A)
  neutral A := R.dir_neutral (ρ A)
  speed A := (R.dir_size (ρ A)).trans (congrArg Real.sqrt (R.code_rate A))
  act g := R.dir_act (ρ.map g.up)
  ten A B := by
    change (sky W).act (ρ.zip A B) ((sky W).ten (R.dir (ρ A)) (R.dir (ρ B))) =
      R.dir (ρ (Reg.prod A B))
    rw [R.dir_ten, R.dir_act]
  ctrl {A B} f := R.dir_ctrl (A := A) (B := B) f

variable {A B : Reg .single}

theorem source_ten (x : R.source.V A) (y : R.source.V B) :
    R.source.V.ten x y =
      R.horizon.web.act (ρ.zip A B) (R.horizon.web.ten (A := ρ A) (B := ρ B) x y) := by
  have small := R.source.horizon.limit_gten (A := A) (B := B)
    (Tra.lim_rep (D := R.source.horizon.D A) x)
    (Tra.lim_rep (D := R.source.horizon.D B) y)
  have large := R.horizon.limit_gten (A := ρ A) (B := ρ B)
    (Tra.lim_rep (D := R.horizon.D (ρ A)) x)
    (Tra.lim_rep (D := R.horizon.D (ρ B)) y)
  exact small.unique (R.horizon.limit_gact large (ρ.zip A B))

def site : Ent.Site R.source.geo R.horizon.web ρ where
  apply x := R.source.embed x
  dist x y := R.source.embed_dist x y
  zero {A} := R.source.embed_zero (A := A)
  act g x := R.source.embed_act g x
  tensor x y := (R.source.embed_ten x y).trans
    (R.source_ten (R.source.embed x) (R.source.embed y))

theorem site_center (x : R.source.geo A) :
    Center (W := R.horizon.web) (A := ρ A) (R.site x) :=
  TrivialCenter.center (W := R.horizon.web) (A := ρ A) _ (R.source.embed_len x)

theorem site_dil (t : ℝ) (x : R.source.geo A) :
    R.site (dil t x) = dil t (R.site x) :=
  R.source.embed_dil t x

theorem site_cadd (x y : R.source.geo A) :
    R.site (cadd x y) = cadd (R.site x) (R.site y) :=
  R.source.embed_cadd x y

end Rays
end Conjectures.Bsd.BookModel.Print.RateRows

end

end FromExtraRateSky
