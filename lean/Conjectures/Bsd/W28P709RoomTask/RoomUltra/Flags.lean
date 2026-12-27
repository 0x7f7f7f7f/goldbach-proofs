import Conjectures.Bsd.W28P709RoomTask.RoomLift.FreeTangent

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RadcomC09C10.UPLink

/- A sum of two step flags has breakpoints among the pairwise sums.
   This lets us lift a finite filtration without a choice of a limit flag. -/
section Grids
variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]
  {p q : Levels} {x y : X}

theorem cut_grid_add (hx : p.Supports x) (hy : q.Supports y) (t : ℝ) :
    HeckeWeil.AR.cut (cadd x y) t = ⨆ i, HeckeWeil.AR.cut x (p i) ⊓ HeckeWeil.AR.cut y (t - p i) := by
  have ev : ∀ᶠ s in 𝓝[<] t, ∀ i, HeckeWeil.AR.cut y (s - p i) = HeckeWeil.AR.cut y (t - p i) := by
    refine eventually_all.mpr fun i => ?_
    have h : Tendsto (fun s => s - p i) (𝓝[<] t) (𝓝[≤] (t - p i)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).sub_const _,
          eventually_mem_nhdsWithin.mono fun s hs => sub_le_sub (show s < t from hs).le le_rfl⟩
    exact (h.eventually (q.eventually_left _)).mono fun _ e => hy e
  obtain ⟨s, hs, eq⟩ := (eventually_mem_nhdsWithin.and ev).exists
  refine le_antisymm ((cut_cadd_le x y (show s < t from hs)).trans (iSup_le fun a => ?_))
    (iSup_le fun i => ?_)
  · cases a using p.cases with
    | lo h =>
      refine le_iSup_of_le 0 ?_
      rw [← eq]
      exact inf_le_inf (by rw [hx.lo (show p 0 ≤ p.lo from le_rfl)]; exact le_top)
        (antitone_cut y (sub_le_sub_left h _))
    | hi h => rw [hx.hi h, bot_inf_eq]; exact bot_le
    | gap i l r =>
      refine le_iSup_of_le i.succ ?_
      rw [← eq, hx.gap i l r]
      exact inf_le_inf le_rfl (antitone_cut y (sub_le_sub_left r _))
  · simpa using inf_le_cut_cadd x y (p i) (t - p i)

theorem supports_grid_add {r : Levels}
    (hr : ∀ i j, p i + q j ∈ Set.range r) (hx : p.Supports x) (hy : q.Supports y) :
    r.Supports (cadd x y) := by
  intro s t h
  rw [cut_grid_add hx hy, cut_grid_add hx hy]
  refine iSup_congr fun i => congrArg (HeckeWeil.AR.cut x (p i) ⊓ ·) (hy fun j => ?_)
  obtain ⟨k, hk⟩ := hr i j
  simpa only [sub_le_iff_le_add, add_comm (q j), hk] using h k

end Grids

variable {ι : Type} {U : Ultrafilter ι} {C : ι → Sheet}
  [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).Length] [∀ i, (C i).Complete] [∀ i, (C i).ProductLength]
  {u : UPBundle U C} {G : Sheet} {g : u.D.Map G} [g.PP]

variable {l m n : UPLink u g}

theorem bot_rep (l : UPLink u g) : l.Cut (fun _ => ⊥) ⊥ := by
  apply Cut.mkRep (.of_forall fun _ => bot_le)
  rw [u.data.cut_bot, l.toLink.cut_bot]

theorem full_rep (l : UPLink u g) : l.Cut (fun i => (l.src i).full) l.tgt.full := by
  apply Cut.mkRep (.of_forall fun _ => le_rfl)
  rw [u.data.cut_full l.fits]
  exact l.toLink.cut_full

theorem Cut.congr_src {A B : ∀ i, (C i).Cut} {a : G.Cut} (h : l.Cut A a)
    (e : ∀ᶠ i in U, A i = B i) : l.Cut B a :=
  Cut.mkRep ((h.host.and e).mono fun _ z => z.2 ▸ z.1)
    (by rw [← u.data.cut_congr e]; exact h.rep)

variable [G.Length] [G.Complete]

theorem Cut.finite_sup {κ : Type*} [Finite κ]
    {A : ∀ i, κ → Set.Iic (l.src i).full} {a : κ → Set.Iic l.tgt.full}
    (h : ∀ k, l.Cut (fun i => (A i k).val) (a k).val) :
    l.Cut (fun i => (⨆ k, A i k).val) (⨆ k, a k).val := by
  let := Fintype.ofFinite κ
  have aux (s : Finset κ) :
      l.Cut (fun i => (s.sup (A i)).val) (s.sup a).val := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact l.bot_rep
    | @insert k s hk ih =>
      simp only [Finset.sup_insert]
      exact (h k).sup ih
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_pos] using aux Finset.univ


theorem lift_steps [g.CutSurj] (l : UPLink u g) {x : l.tgt.Flag} (hx : Simple x) :
    ∃ (p : Levels) (xs : ∀ i, (l.src i).Flag),
      p.Supports x ∧ (∀ i, p.Supports (xs i)) ∧
      ∀ t, l.Cut (fun i => (xs i).atCut t) (x.atCut t) := by
  obtain ⟨p, hp⟩ := hx.levels
  choose a ha ra using fun j => l.cut_all (p.sample x j).property
  let b (i) (j) : Set.Iic (l.src i).full := ⟨a j i, ha j i⟩
  refine ⟨p, (fun i => p.flag (b i)), hp, fun _ => p.supports_flag _, fun t => ?_⟩
  have e : HeckeWeil.AR.cut x t = p.extend (p.sample x) t := by
    have h := congrArg (fun z : l.tgt.Flag => HeckeWeil.AR.cut z t) hp.round
    exact h.symm.trans (congrFun (p.cut_flag_eq (p.sample x)) t)
  simp only [F.atCut, p.cut_flag_eq, e, Levels.extend]
  apply Cut.finite_sup
  intro j
  by_cases h : t ≤ p j
  case neg =>
    simp only [iSup_neg h]
    exact l.bot_rep
  simp only [iSup_pos h]
  cases j using Fin.cases with
  | zero => exact l.full_rep
  | succ j => exact ra j

theorem pair_limit [g.LengthPreserving] {p : Levels}
    {xs : ∀ i, (l.src i).Flag} {x : l.tgt.Flag}
    (hx : p.Supports x) (hs : ∀ i, p.Supports (xs i))
    (hc : ∀ t, l.Cut (fun i => (xs i).atCut t) (x.atCut t))
    {A : ∀ i, (C i).Cut} {a : G.Cut} (ha : l.Cut A a) :
    Tendsto (fun i => pair (xs i) (indic ((l.src i).full.bound (A i)))) U
      (𝓝 (pair x (indic (l.tgt.full.bound a)))) := by
  have hb := ha.inf l.full_rep
  simp only [indic, Levels.Supports.pair_ind_eq hx,
    fun i => Levels.Supports.pair_ind_eq (hs i)]
  refine Tendsto.add (Tendsto.const_mul _ ?_) (tendsto_finsetSum _ fun j _ => ?_)
  · exact hb.conv
  · exact ((hc (p j.succ)).inf hb).conv.const_mul _

variable [G.Tensor] [g.Sym]

def tensorLink (l m : UPLink u g) : UPLink u g where
  src i := l.src i * m.src i
  tgt := l.tgt * m.tgt
  fits := u.fits_mul l.fits m.fits
  dom := by rw [u.ob_mul l.fits m.fits]; exact (l.toLink * m.toLink).dom
  iso := (l.toLink * m.toLink).iso
  iso_on := by rw [u.ob_mul l.fits m.fits]; exact (l.toLink * m.toLink).iso_on
  isIso := (l.toLink * m.toLink).isIso

theorem tensorLink_spec (l m : UPLink u g) : l.IsMul m (l.tensorLink m) :=
  ⟨rfl, rfl, rfl⟩

variable [G.Rectangle] [G.ProductLength] [g.Rect]

theorem tensor_steps {p q : Levels}
    {xs : ∀ i, (l.src i).Flag} {x : l.tgt.Flag}
    {ys : ∀ i, (m.src i).Flag} {y : m.tgt.Flag}
    (hx : p.Supports x) (hs : ∀ i, p.Supports (xs i))
    (hc : ∀ t, l.Cut (fun i => (xs i).atCut t) (x.atCut t))
    (hy : q.Supports y) (ht : ∀ i, q.Supports (ys i))
    (hd : ∀ t, m.Cut (fun i => (ys i).atCut t) (y.atCut t)) :
    ∃ r : Levels, r.Supports (l.tgt.tensorFlag m.tgt x y) ∧
      (∀ i, r.Supports ((l.src i).tensorFlag (m.src i) (xs i) (ys i))) ∧
      ∀ t, (l.tensorLink m).Cut
        (fun i => ((l.src i).tensorFlag (m.src i) (xs i) (ys i)).atCut t)
        ((l.tgt.tensorFlag m.tgt x y).atCut t) := by
  let f (ij : Fin (p.n+1) × Fin (q.n+1)) := p ij.1 + q ij.2
  obtain ⟨r, hr⟩ := Levels.exists_range (Set.finite_range f) (Set.range_nonempty f)
  have hsum (i j) : p i + q j ∈ Set.range r := by rw [hr]; exact ⟨(i,j), rfl⟩
  have left {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.Complete] [D.ProductLength]
      {A : D.Ob} {a : A.Flag} (B : D.Ob) (h : p.Supports a) : p.Supports (A.lFlag B a) := by
    intro s t e
    apply Subtype.ext
    change (A.lFlag B a).atCut s = (A.lFlag B a).atCut t
    rw [A.atCut_lFlag, A.atCut_lFlag, F.atCut, F.atCut, h e]
  have right {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.Complete] [D.ProductLength]
      {B : D.Ob} {b : B.Flag} (A : D.Ob) (h : q.Supports b) : q.Supports (A.rFlag B b) := by
    intro s t e
    apply Subtype.ext
    change (A.rFlag B b).atCut s = (A.rFlag B b).atCut t
    rw [A.atCut_rFlag, A.atCut_rFlag, F.atCut, F.atCut, h e]
  refine ⟨r, supports_grid_add hsum (left m.tgt hx) (right l.tgt hy),
    fun i => supports_grid_add hsum (left (m.src i) (hs i)) (right (l.src i) (ht i)), ?_⟩
  intro t
  simp only [F.atCut, Ob.tensorFlag, cut_grid_add (left m.tgt hx) (right l.tgt hy),
    fun i => cut_grid_add (left (m.src i) (hs i)) (right (l.src i) (ht i))]
  apply Cut.finite_sup
  intro j
  apply Cut.inf
  · change (l.tensorLink m).Cut
      (fun i => ((l.src i).lFlag (m.src i) (xs i)).atCut (p j))
      ((l.tgt.lFlag m.tgt x).atCut (p j))
    simp only [Ob.atCut_lFlag]
    exact Cut.mul (l.tensorLink_spec m) (hc _) m.full_rep
  · change (l.tensorLink m).Cut
      (fun i => ((l.src i).rFlag (m.src i) (ys i)).atCut (t - p j))
      ((l.tgt.rFlag m.tgt y).atCut (t - p j))
    simp only [Ob.atCut_rFlag]
    exact Cut.mul (l.tensorLink_spec m) l.full_rep (hd _)

end Conjectures.Bsd.RadcomC09C10.UPLink

end
