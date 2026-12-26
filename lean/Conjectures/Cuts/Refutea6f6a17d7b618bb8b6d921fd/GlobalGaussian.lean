import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.WindowFlow
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Horizon
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.PairLimit

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- Extra.GlobalGaussian -/
noncomputable section FromExtraGlobalGaussian

noncomputable section

namespace Conjectures.Bsd.BookModel.Global

open Conjectures.Bsd.SeedC03.HeckeWeil AR G Ent
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open Conjectures.Bsd.BookModel.Repeat
open Filter MeasureTheory
open scoped Topology

abbrev powerFrame (F : Frame) : Frame :=
  G.Ultra.frame G.Ultra.standard (fun _ => F)

abbrev powers (F : Frame) : Recode F (powerFrame F) :=
  G.Ultra.into (F := fun _ => F) G.Ultra.standard (fun k => powRecode F k.down)

abbrev ambient {F : Frame} (W : Web F) : Web (powerFrame F) :=
  G.Ultra.web (F := fun _ => F) G.Ultra.standard (fun _ => W)

section Normalize

variable {F : Frame} {W : Web F} [Lat W] [Conic W] {A B : F}

private def normalized (x : W A) : ambient W (powers F A) :=
  UL.point G.Ultra.standard (0 : ∀ k : ULift.{1} ℕ, W (powReg A k.down))
    (fun k => atScale x k.down)

private lemma normalized_limit {x : W A} (hx : Center x) :
    UL.Lim (U := G.Ultra.standard)
      (X := fun k : ULift.{1} ℕ => W (powReg A k.down)) (o := 0)
      (fun k => atScale x k.down) (normalized x) := by
  apply UL.Near.lim_point
  refine ⟨dist x 0, ?_⟩
  filter_upwards [G.Ultra.down.eventually (eventually_gt_atTop 0)] with k hk
  exact ((atScale_zero (W := W) A k.down) ▸ atScale_dist hx center_zero hk).le

private lemma normalized_zero (W : Web F) [Lat W] [Conic W] (A : F) :
    normalized (0 : W A) = 0 :=
  (normalized_limit (W := W) (A := A) center_zero).eq UL.lim_zero
    (fun k => atScale_zero A k.down)

private lemma normalized_dist {x y : W A} (hx : Center x) (hy : Center y) :
    dist (normalized x) (normalized y) = dist x y :=
  tendsto_nhds_unique_of_eventuallyEq ((normalized_limit hx).dist (normalized_limit hy))
    tendsto_const_nhds ((G.Ultra.down.eventually (eventually_gt_atTop 0)).mono
      (fun _ hk => atScale_dist hx hy hk))

private lemma normalized_act {x : W A} (hx : Center x) (g : F.Gate A B) :
    normalized (W.act g x) = (ambient W).act ((powers F).map g) (normalized x) := by
  have moved := UL.Lim.gact (U := G.Ultra.standard) (F := fun _ => F)
    (W := fun _ => W) (A := powers F A) (B := powers F B)
    (normalized_limit hx) (fun k => (powRecode F k.down).map g)
  refine (normalized_limit (hx.act g)).eq moved ?_
  intro k
  unfold atScale
  rw [powPt_act, G.act_dil]

private lemma normalized_ten {x : W A} {y : W B} (hx : Center x) (hy : Center y) :
    normalized (W.ten x y) =
      (ambient W).act ((powers F).zip A B) ((ambient W).ten (normalized x) (normalized y)) := by
  have paired := UL.Lim.gten (U := G.Ultra.standard) (F := fun _ => F)
    (W := fun _ => W) (A := powers F A) (B := powers F B)
    (normalized_limit hx) (normalized_limit hy)
  have zipped := UL.Lim.gact (U := G.Ultra.standard) (F := fun _ => F)
    (W := fun _ => W) (A := (powerFrame F).box (powers F A) (powers F B))
    (B := powers F (F.box A B)) paired (fun k => (powRecode F k.down).zip A B)
  refine (normalized_limit (hx.ten hy)).eq zipped ?_
  intro k
  unfold atScale
  rw [powPt_ten, G.ten_dil, G.act_dil]

variable [AllTight W] [TrivialCenter W]

private lemma normalized_call {x y : W A} (hx : Center x) (hy : Center y) (s : ℝ) :
    call (normalized x) (normalized y) s = strike (gauss (dist x y)) s := by
  letI : RateBound G.Ultra.standard (fun k : ULift.{1} ℕ => W (powReg A k.down)) :=
    ⟨⟨1, (tendsto_const_nhds (x := (1 : ℝ))).congr fun k =>
      (Lat.rate_one (W := W) (powReg A k.down)).symm⟩⟩
  exact tendsto_nhds_unique
    ((normalized_limit hx).call (normalized_limit hy) (tendsto_const_nhds (x := s)))
    ((pair_limit hx hy s).comp G.Ultra.down)

private lemma normalized_tight {x : W A} (hx : Center x) : Tight (normalized x) := by
  letI : StrikeAPI := strikeAPI
  letI : DisplAPI.{1} := displAPI
  have h : displ 0 (normalized x) = gauss (dist (0 : W A) x) := by
    apply displ_unique (gauss_int _)
    intro s
    rw [← normalized_call center_zero hx, normalized_zero]
  rw [tight_iff_second, h, gauss_second, size, ← normalized_zero W A,
    normalized_dist hx center_zero, dist_comm x]

end Normalize

section Sites

variable {F : Frame} {E : Geo .single} {W : Web F} [Lat W] [Conic W]
  [AllTight W] [TrivialCenter W] {r : Recode (Ent.frame .single) F}
  (i : Site E W r) (central : ∀ {A : Reg .single} (x : E A), Center (i x))

def tightSite : Site E (ambient W).tight (r.trans (powers F)) where
  apply x := ⟨normalized (i x), normalized_tight (central x)⟩
  dist x y := (normalized_dist (central x) (central y)).trans (i.dist x y)
  zero {A} := by
    apply Region.ext
    change normalized (i (0 : E A)) = 0
    rw [i.zero, normalized_zero]
  act {A B} g x := by
    apply Region.ext
    change normalized (i (g.act x)) =
      (ambient W).act ((powers F).map (r.map g.up)) (normalized (i x))
    rw [i.act, normalized_act (central x)]
  tensor {A B} x y := by
    apply Region.ext
    change normalized (i (Ent.tensor x y)) =
      (ambient W).act ((r.trans (powers F)).zip A B)
        ((ambient W).ten (normalized (i x)) (normalized (i y)))
    rw [i.tensor, Recode.trans_zip, Web.act_seq,
      normalized_act ((central x).ten (central y)), normalized_ten (central x) (central y)]

lemma tightSite_call {A : Reg .single} (x y : E A) (s : ℝ) :
    call (tightSite i central x) (tightSite i central y) s =
      strike (gauss (dist x y)) s := by
  rw [← i.dist x y]
  exact normalized_call (central x) (central y) s

end Sites

private def postSite {F : Frame} {E : Geo .single} {Y Z : Web F}
    {r : Recode (Ent.frame .single) F} (j : Site E Y r) (e : Emb Y Z) :
    Site E Z r where
  apply x := e (j x)
  dist x y := (e.dist (j x) (j y)).trans (j.dist x y)
  zero {A} := by rw [j.zero, e.zero]
  act g x := by rw [j.act, e.act]
  tensor x y := by rw [j.tensor, e.act, e.ten]

theorem exists_global_gaussian {F : Frame} [Copies F] (W : Web F)
    [Lat W] [Conic W] [Blocks W] [AllTight W] [TrivialCenter W] (hw : W.Windows)
    {E : Geo .single} (r : Recode (Ent.frame .single) F) (i : Site E W r)
    (central : ∀ {A : Reg .single} (x : E A), Center (i x)) :
    ∃ (F' : Frame) (_ : Copies F') (V : Web F') (_ : Lat V) (_ : Conic V)
      (_ : Blocks V) (_ : AllTight V) (_ : TrivialCenter V)
      (r' : Recode (Ent.frame .single) F') (j : Site E V r'),
      V.Windows ∧ V.Corner ∧
        (∀ {A : Reg .single} (x y : E A), displ (j x) (j y) = gauss (dist x y)) := by
  have hu : (ambient W).Windows :=
    G.Ultra.windows G.Ultra.standard (Fs := fun _ => F) (W := fun _ => W) (fun _ => hw)
  have ht : (ambient W).tight.Windows :=
    Web.Windows.sub hu (fun A => tightSet (ambient W A))
  have hd : (Dup.web (ambient W).tight).Windows := Web.windows_dup ht
  let e := Dup.inject (ambient W).tight
  have law : e.Law := Dup.inject_law (W := (ambient W).tight)
  refine ⟨powerFrame F, inferInstance, Dup.web (ambient W).tight,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    r.trans (powers F), postSite (tightSite i central) e, hd, Web.Windows.corner hd, ?_⟩
  intro A x y
  letI : StrikeAPI := strikeAPI
  letI : DisplAPI.{1} := displAPI
  apply displ_unique (gauss_int _)
  intro s
  exact (law.call (tightSite i central x) (tightSite i central y) s).trans
    (tightSite_call i central x y s)

end Conjectures.Bsd.BookModel.Global

end

end FromExtraGlobalGaussian
