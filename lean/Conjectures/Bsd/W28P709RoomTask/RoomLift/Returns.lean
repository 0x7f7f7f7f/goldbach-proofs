import Conjectures.Bsd.W28P709RoomTask.RoomLift.LiftTangent

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM Cat/UP, Hub/Spect, Hub/Sat, C09/Star and C09/Masks.
   Return only the required bundles and generic cuts along the same diagonal. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10 Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RadcomC06Faithful
open Arr Map
variable {C E : Sheet} [C.Tensor] [E.Tensor] [C.Rectangle] [E.Rectangle]
    [C.Length] [E.Length] {n : ℕ}
    {F : C.Map E} [F.PP] [F.Sym] [F.Rect] [F.LengthPreserving]
    {D : C.Cut} {K K' : Fin n → C.Cut} {r : ℝ}

section
variable (t p x : F.Link)
  (d : D ≤ (t.src*p.src).full)
  (k : ∀ j, K j ≤ t.src.full)
  (k' : ∀ j, K' j ≤ t.src.full)

include d k

private theorem len_spect_map {M : C.Cut} {Z : Fin n → C.Cut}
    (m : M ≤ (p.src*x.src).full) (z : ∀ j, Z j ≤ (p.src*x.src).full) :
    len (spectCut t.tgt p.tgt ((t*p).cut D) (fun j => t.cut (K j)) x.tgt
        ((p*x).cut M) (fun j => (p*x).cut (Z j))) =
    len (spectCut t.src p.src D K x.src M Z) := by
  rw [← (t*p*x).len_cut (spectCut_le (X := x.src) d)]
  symm
  congr 1
  unfold spectCut
  apply spectFold_map (t*p*x).cut_inf
  · rw [Link.cut_inf, Link.cut_mul _ _ d le_rfl, x.cut_full, mul_assoc,
        Link.cut_mul _ _ le_rfl m, t.cut_full]
  · intro j
    rw [Link.cut_sup, mul_assoc,
        Link.cut_mul _ _ (k j) (show (p.src*x.src).full ≤ _ from le_rfl),
        (p*x).cut_full_of (X := p.src*x.src) rfl, Link.cut_mul _ _ le_rfl (z j), t.cut_full]
    rfl

include k'

theorem SpectBound.reflectLink [F.Total]
    (h : SpectBound t.tgt p.tgt ((t*p).cut D)
      (fun j => t.cut (K j)) (fun j => t.cut (K' j)) r) :
    SpectBound t.src p.src D K K' r := by
  refine ⟨d, k, k', fun X => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : F.Link, x.src = X := ⟨F.link X, F.src_link (F.dom_all _)⟩
  intro M Z m z
  rw [← len_spect_map t p x d k m z,
      ← len_spect_map t p x d k' m z, ← x.rk_tgt]
  exact h.bound _ _ _ ((p*x).cut_le_full _) (fun _ => (p*x).cut_le_full _)

omit d k k' in
theorem SpectBound.pushLink [F.CutSurj] [F.EssSurj]
    (h : SpectBound t.src p.src D K K' r) :
    SpectBound t.tgt p.tgt ((t*p).cut D)
      (fun j => t.cut (K j)) (fun j => t.cut (K' j)) r := by
  refine ⟨(t*p).cut_le_full _, fun _ => t.cut_le_full _, fun _ => t.cut_le_full _, fun Y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : F.Link, x.tgt = Y := EssSurj.ess_surj Y
  intro M' Z' m' z'
  obtain ⟨M, m, rfl⟩ := (p*x).cut_surj m'
  choose Z z eq using fun j => (p*x).cut_surj (z' j)
  rw [← funext eq, len_spect_map t p x h.d_le h.k_le m z,
      len_spect_map t p x h.d_le h.k'_le m z, x.rk_tgt]
  exact h.bound x.src M Z m z

end

variable {T P : C.Ob}

section
variable (F) [F.StrictMul] [F.Total]

-- Spell links in canonical case (strict).
omit [C.Rectangle] [C.Length] [F.Rect] [F.LengthPreserving] in
private theorem spect_map_link_iff (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full)
    (k' : ∀ j, K' j ≤ T.full) :
    SpectBound (F.ob T) (F.ob P) (F.cut D)
      (fun j => F.cut (K j)) (fun j => F.cut (K' j)) r ↔
    SpectBound (F.link T).tgt (F.link P).tgt ((F.link T * F.link P).cut D)
      (fun j => (F.link T).cut (K j)) (fun j => (F.link T).cut (K' j)) r := by
  rw [F.tgt_link (F.dom_all _), F.tgt_link (F.dom_all _), ← F.link_mul (F.dom_all _) (F.dom_all _), F.link_cut (F.dom_all _) d]
  rw [funext (fun j => F.link_cut (F.dom_all _) (k j)), funext (fun j => F.link_cut (F.dom_all _) (k' j))]

theorem SpectBound.reflect (d : D ≤ (T*P).full) (k : ∀ j, K j ≤ T.full) (k' : ∀ j, K' j ≤ T.full)
    (h : SpectBound (F.ob T) (F.ob P) (F.cut D)
      (fun j => F.cut (K j)) (fun j => F.cut (K' j)) r) :
    SpectBound T P D K K' r := by
  rw [spect_map_link_iff F d k k'] at h
  have ht := F.src_link (F.dom_all T)
  have hp := F.src_link (F.dom_all P)
  have g := SpectBound.reflectLink (F.link T) (F.link P)
    (D := D) (K := K) (K' := K') (by rwa [ht,hp]) (by rwa [ht]) (by rwa [ht]) h
  rwa [ht,hp] at g

end

end Conjectures.Bsd.RadcomC06Faithful

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10 Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RadcomC09C10
open Sheet.Map
variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet}
  [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]
  {u : UPBundle U C} {E : Sheet} {F : u.D.Map E} [F.PP]

namespace UPBundle
variable {A B : ∀ i, (C i).Cut} {X : ∀ i, (C i).Ob} (u)
lemma mono (b : UP.FitsCut U B) (h : ∀ᶠ i in U, A i ≤ B i) :
    u.data.cut A ≤ u.data.cut B := by
  rw [← inf_eq_left, ← u.data.cut_inf (b.mono h) b]
  exact u.data.cut_congr (h.mono fun _ => inf_eq_left.mpr)

lemma onFull (x : UP.Fits U X) (h : ∀ᶠ i in U, A i ≤ (X i).full) :
    u.data.cut A ≤ (u.data.ob X).full := by
  rw [← u.data.cut_full x]
  exact u.mono (.full x) h

lemma lift_on (x : UP.Fits U X) {a : u.D.Cut} (h : a ≤ (u.data.ob X).full) :
    ∃ A, (∀ i, A i ≤ (X i).full) ∧ u.data.cut A = a := by
  obtain ⟨A, ha, rfl⟩ := u.data.cut_lift a
  refine ⟨fun i => A i ⊓ (X i).full, fun _ => inf_le_right, ?_⟩
  rw [u.data.cut_inf ha (.full x), u.data.cut_full x, inf_eq_left.mpr h]

lemma rk (x : UP.Fits U X) :
    Tendsto (fun i => (X i).rk) U (𝓝 (u.data.ob X).rk) := by
  have h := u.data.cut_len (.full x)
  rw [u.data.cut_full x] at h
  exact h
end UPBundle

namespace UPLink
variable {l m n : UPLink u F} {A B : ∀ i, (C i).Cut} {a b : E.Cut}
lemma Cut.rep (h : l.Cut A a) : l.toLink.cut (u.data.cut A) = a := by
  rw [← h.eq, cut, u.data.cut_congr (h.host.mono fun i hi => inf_eq_left.mpr hi)]

lemma Cut.fits (h : l.Cut A a) : UP.FitsCut U A :=
  .mono (.full l.fits) h.host

lemma Cut.le_full (h : l.Cut A a) : a ≤ l.tgt.full :=
  h.rep ▸ l.toLink.cut_le_full _

lemma Cut.mkRep (h : ∀ᶠ i in U, A i ≤ (l.src i).full)
    (e : l.toLink.cut (u.data.cut A) = a) : l.Cut A a := by
  refine ⟨h, ?_⟩
  rw [cut, u.data.cut_congr (h.mono fun i hi => inf_eq_left.mpr hi), e]

lemma Cut.mono (h : l.Cut A a) (g : l.Cut B b) (z : ∀ᶠ i in U, A i ≤ B i) :
    a ≤ b := by
  rw [← h.rep, ← g.rep]
  exact l.toLink.cut_mono (u.mono g.fits z)

lemma Cut.inf (h : l.Cut A a) (g : l.Cut B b) :
    l.Cut (fun i => A i ⊓ B i) (a ⊓ b) := by
  apply Cut.mkRep (h.host.mono fun _ e => inf_le_of_left_le e)
  rw [u.data.cut_inf h.fits g.fits, Link.cut_inf, h.rep, g.rep]

lemma Cut.sup (h : l.Cut A a) (g : l.Cut B b) :
    l.Cut (fun i => A i ⊔ B i) (a ⊔ b) := by
  apply Cut.mkRep ((h.host.and g.host).mono fun _ e => sup_le e.1 e.2)
  rw [u.data.cut_sup h.fits g.fits, Link.cut_sup, h.rep, g.rep]

lemma Cut.conv [E.Length] [F.LengthPreserving] (h : l.Cut A a) :
    Tendsto (fun i => len (A i)) U (𝓝 (len a)) := by
  rw [← h.rep, l.toLink.len_cut (u.onFull l.fits h.host)]
  exact u.data.cut_len h.fits

lemma Cut.distance [E.Length] [F.LengthPreserving] (h : l.Cut A a) (g : l.Cut B b) :
    Tendsto (fun i => dist (A i) (B i)) U (𝓝 (dist a b)) :=
  (h.conv.sub (h.inf g).conv).add (g.conv.sub (g.inf h).conv)

lemma cut_all [F.CutSurj] (l : UPLink u F) (ha : a ≤ l.tgt.full) :
    ∃ A, (∀ i, A i ≤ (l.src i).full) ∧ l.Cut A a := by
  obtain ⟨x,hx,rfl⟩ := l.toLink.cut_surj ha
  obtain ⟨A,hA,rfl⟩ := u.lift_on l.fits hx
  exact ⟨A,hA,Cut.mkRep (.of_forall hA) rfl⟩

variable {f : ∀ i, (C i).Arr} {g : E.Arr}
lemma Arr.fitted (h : l.Arr m f g) : UP.FitsArr U f :=
  ⟨Conjectures.Bsd.DiagFirst.fits_congr l.fits (h.host.mono fun _ e => e.src.symm),
   Conjectures.Bsd.DiagFirst.fits_congr m.fits (h.host.mono fun _ e => e.tgt.symm)⟩

lemma Arr.typed (h : l.Arr m f g) :
    Sheet.Arr.On (u.data.arr f) l.toLink.src m.toLink.src :=
  ⟨(u.data.src_arr _).trans (u.data.ob_congr (h.host.mono fun _ e => e.src)),
   (u.data.tgt_arr _).trans (u.data.ob_congr (h.host.mono fun _ e => e.tgt))⟩

lemma Arr.rep (h : l.Arr m f g) : l.toLink.arr m.toLink (u.data.arr f) = g := by
  rw [← h.eq, Link.arr, Sheet.Arr.comp_assoc]
  rfl

lemma Arr.map (h : l.Arr m f g) (c : l.Cut A a) :
    m.Cut (fun i => (f i).map (A i)) (g.map a) := by
  apply Cut.mkRep (h.host.mono fun i e => by rw [← e.tgt]; exact Sheet.Arr.map_le_full ..)
  rw [u.data.cut_map h.fitted c.fits, Link.cut_map _ _ _ h.typed, c.rep, h.rep]

lemma Arr.comap (h : l.Arr m f g) (c : m.Cut B b) :
    l.Cut (fun i => (f i).comap (B i)) (g.comap b) := by
  apply Cut.mkRep (h.host.mono fun i e => by rw [← e.src]; exact Sheet.Arr.comap_le_full ..)
  rw [u.data.cut_comap h.fitted c.fits, Link.cut_comap _ _ _ h.typed, c.rep, h.rep]

variable [E.Tensor] [F.Sym]
lemma mul_link (e : l.IsMul m n) : n.toLink = l.toLink * m.toLink := by
  apply Link.ext
  · exact (congrArg u.data.ob e.1).trans (u.ob_mul l.fits m.fits)
  · exact e.2.2

lemma Cut.mul [E.Rectangle] [F.Rect] (e : l.IsMul m n) (h : l.Cut A a) (g : m.Cut B b) :
    n.Cut (fun i => A i * B i) (a * b) := by
  apply Cut.mkRep
  · rw [e.1]
    exact (h.host.and g.host).mono fun _ w => Cut.mul_le_full w.1 w.2
  rw [mul_link e, u.cut_mul h.fits g.fits,
    Link.cut_mul _ _ (u.onFull l.fits h.host) (u.onFull m.fits g.host), h.rep, g.rep]
end UPLink
end Conjectures.Bsd.RadcomC09C10

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RadcomC09C10
open Sheet.Map
variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} {C : ι → Sheet}
  [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]
  {u : UPBundle U C} {E : Sheet} {F : u.D.Map E} [F.PP]

open Conjectures.Bsd.SpineP677.C10.UPRep (fitsCut_mul)
namespace UPBundle
variable {T P X : ∀ i, (C i).Ob} {D M : ∀ i, (C i).Cut} {n : ℕ}
  {K K' Z : ∀ i, Fin n → (C i).Cut}
lemma spect_conv (u : UPBundle U C) (t : UP.Fits U T) (p : UP.Fits U P) (x : UP.Fits U X)
    (d : UP.FitsCut U D) (k : ∀ j, UP.FitsCut U (fun i => K i j))
    (m : UP.FitsCut U M) (z : ∀ j, UP.FitsCut U (fun i => Z i j)) :
    Tendsto (fun i => len (spectCut (T i) (P i) (D i) (K i) (X i) (M i) (Z i))) U
      (𝓝 (len (spectCut (u.data.ob T) (u.data.ob P) (u.data.cut D)
        (fun j => u.data.cut fun i => K i j) (u.data.ob X) (u.data.cut M)
        (fun j => u.data.cut fun i => Z i j)))) := by
  suffices H : UP.FitsCut U (fun i => spectCut (T i) (P i) (D i) (K i) (X i) (M i) (Z i)) ∧
      u.data.cut (fun i => spectCut (T i) (P i) (D i) (K i) (X i) (M i) (Z i)) =
        spectCut (u.data.ob T) (u.data.ob P) (u.data.cut D)
          (fun j => u.data.cut fun i => K i j) (u.data.ob X) (u.data.cut M)
          (fun j => u.data.cut fun i => Z i j) by
    rw [← H.2]
    exact u.data.cut_len H.1
  unfold spectCut
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.fold_empty]
    constructor
    · exact .mono (fitsCut_mul d (.full x)) (.of_forall fun _ => inf_le_left)
    · rw [u.data.cut_inf (fitsCut_mul d (.full x)) (fitsCut_mul (.full t) m),
          u.cut_mul d (.full x), u.cut_mul (.full t) m, u.data.cut_full x, u.data.cut_full t]
  | cons j _ _ ih =>
    simp only [Finset.fold_cons]
    constructor
    · exact .mono ih.1 (.of_forall fun _ => inf_le_right)
    · have px := u.fits_mul p x
      have b := fitsCut_mul (k j) (.full px)
      have c := fitsCut_mul (.full t) (z j)
      rw [u.data.cut_inf (.sup b c) ih.1, u.data.cut_sup b c, ih.2,
        u.cut_mul (k j) (.full px), u.cut_mul (.full t) (z j),
        u.data.cut_full px, u.data.cut_full t, u.ob_mul p x]

theorem spect_bound (u : UPBundle U C) (t : UP.Fits U T) (p : UP.Fits U P)
    {R : ι → ℝ} {r : ℝ} (hr : Tendsto R U (𝓝 r))
    (h : ∀ᶠ i in U, SpectBound (T i) (P i) (D i) (K i) (K' i) (R i)) :
    SpectBound (u.data.ob T) (u.data.ob P) (u.data.cut D)
      (fun j => u.data.cut fun i => K i j) (fun j => u.data.cut fun i => K' i j) r := by
  have d := h.mono fun _ e => e.d_le
  have k := fun j => h.mono fun _ e => e.k_le j
  have k' := fun j => h.mono fun _ e => e.k'_le j
  refine ⟨?_, fun j => u.onFull t (k j), fun j => u.onFull t (k' j), ?_⟩
  · rw [← u.ob_mul t p]
    exact u.onFull (u.fits_mul t p) d
  intro Y
  obtain ⟨X,x,rfl⟩ := u.data.ob_lift Y
  intro m z hm hz
  rw [← u.ob_mul p x] at hm hz
  obtain ⟨M,hM,rfl⟩ := u.lift_on (u.fits_mul p x) hm
  choose Z hZ eq using fun j => u.lift_on (u.fits_mul p x) (hz j)
  rw [← funext eq]
  have df := (UP.FitsCut.full (u.fits_mul t p)).mono d
  have mf := (UP.FitsCut.full (u.fits_mul p x)).mono (.of_forall hM)
  have zf := fun j => (UP.FitsCut.full (u.fits_mul p x)).mono (.of_forall (hZ j))
  have a := u.spect_conv (K := K) (Z := fun i j => Z j i) t p x df
      (fun j => (UP.FitsCut.full t).mono (k j)) mf zf
  have b := u.spect_conv (K := K') (Z := fun i j => Z j i) t p x df
      (fun j => (UP.FitsCut.full t).mono (k' j)) mf zf
  exact le_of_tendsto_of_tendsto (a.sub b).abs (hr.mul (u.rk x)) (h.mono fun i hi =>
    hi.bound (X i) (M i) (fun j => Z j i) (hM i) (fun j => hZ j i))
end UPBundle

namespace UPLink
variable [E.Tensor] [E.Length] [E.Rectangle] [F.Sym] [F.Rect] [F.LengthPreserving]
  [F.CutSurj] [F.EssSurj] {n : ℕ}
  {D : ∀ i, (C i).Cut} {K K' : ∀ i, Fin n → (C i).Cut}
  {d : E.Cut} {k k' : Fin n → E.Cut}
lemma spect_limit {t p y : UPLink u F} (e : t.IsMul p y)
    (hd : y.Cut D d) (hk : ∀ j, t.Cut (fun i => K i j) (k j))
    (hk' : ∀ j, t.Cut (fun i => K' i j) (k' j))
    {R : ι → ℝ} {r : ℝ} (hr : Tendsto R U (𝓝 r))
    (h : ∀ᶠ i in U, SpectBound (t.src i) (p.src i) (D i) (K i) (K' i) (R i)) :
    SpectBound t.tgt p.tgt d k k' r := by
  have res := SpectBound.pushLink t.toLink p.toLink (u.spect_bound t.fits p.fits hr h)
  rw [← hd.rep, mul_link e, ← funext (fun j => (hk j).rep), ← funext (fun j => (hk' j).rep)]
  exact res
end UPLink

end Conjectures.Bsd.RadcomC09C10

namespace Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra
theorem Diag.strongSpect {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι} {W V : Conjectures.Bsd.SeedC03.Coh} [W.Core] [V.Core]
    {up : UPBundle U (fun _ => W.G)} {L : Ultra U (fun _ => W) V up} (δ : Const L) : Conjectures.Bsd.RadcomC06Faithful.StrongSpect δ.toStrong := by
  intro A B ha hb n D K H r h
  have hh : ∀ᶠ _i in (U : Filter ι), SpectBound (W.η.ob A) (W.η.ob B) D K H r := .of_forall fun _ => h
  rw [← δ.law.tgt, ← δ.law.tgt]
  refine UPLink.spect_limit (r := r) (K := fun _ => K) (K' := fun _ => H)
    (δ.law.mul _ _) (δ.law.cut h.d_le) (fun j => δ.law.cut (h.k_le j))
    (fun j => δ.law.cut (h.k'_le j)) tendsto_const_nhds ?_
  rw [δ.law.src, δ.law.src]
  exact hh
end Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RadcomC09C10.Ultra
open Cardinal hiding mk

universe u

variable {k : Cardinal.{1}} {W V : Coh} [W.Core] [V.Core]

section weight

/-!
Coding ≤ κ using small-index families; need the family only on
an ultrafilter-large set. Replace all entries with codes in one fixed
type (`k.out`).
-/

variable {ι : Type u} [Small.{0} ι] {U : Ultrafilter ι}

private lemma small_covered {T : Type 1} (hk : SaturationCard k)
    (s : Type 1) (hs : #s ≤ k) (R : ((ι → s) → T → Prop)) :
    ∃ t : Set T, #t ≤ k ∧ (∀ x ∈ t, ∃ a, R a x) ∧ ∀ a, (∃ x, R a x) → ∃ x ∈ t, R a x := by
  obtain ⟨j,⟨e⟩⟩ := Small.equiv_small.{0} (α := ι)
  let I := {a : j → s // ∃ x, R (a ∘ e) x}
  choose f hf using fun i : I => i.property
  refine ⟨Set.range f, mk_range_le.trans ?_, ?_, ?_⟩
  · refine (mk_subtype_le _).trans ?_
    rw [mk_arrow, Cardinal.lift_uzero]
    exact (power_le_power_right hs).trans (hk.pow j)
  · rintro _ ⟨i,rfl⟩
    exact ⟨_, hf i⟩
  · intro a h
    have g : (a ∘ e.symm) ∘ e = a := by ext; simp
    let i : I := ⟨a ∘ e.symm, by rw [g]; exact h⟩
    exact ⟨f i,⟨i,rfl⟩, g ▸ hf i⟩

private lemma decoder {T : Type 1} (s : Set T) (h : #s ≤ k) [Nonempty T] :
    ∃ d : k.out → T, s ⊆ Set.range d := by
  classical
  obtain ⟨e⟩ : #s ≤ #(k.out) := (mk_out k).symm ▸ h
  refine ⟨Function.extend e Subtype.val (fun _ => Classical.ofNonempty), fun t ht => ?_⟩
  exact ⟨e ⟨t,ht⟩, e.injective.extend_apply ..⟩


variable [Small.{1} ι] [UPTheory] {up : UPBundle U (fun _ => W.G)} (L : Ultra U (fun _ => W) V up) [L.BundleLaws] (δ : Const L)

lemma surj_tgt {A : V.C.Ob} (h : V.Bundle A) : ∃ a : L.BLink, a.tgt = A := by
  obtain ⟨X,l,p⟩ := L.passLaw.exists_src h
  exact ⟨⟨X,A,l,p⟩,rfl⟩

include δ in
lemma pass_iso (a b : L.BLink)
    (h : ∀ᶠ i in U, ∃ f : W.C.Arr, Arr.On f (a.src i) (b.src i) ∧ f.Iso) :
    ∃ f : V.C.Arr, Arr.On f a.tgt b.tgt ∧ f.Iso := by
  obtain ⟨f,h⟩ := h.choice
  have laws : L.BundleLaws := inferInstance
  have p := laws.arr a b (h.mono fun _ h => h.1)
  let z : L.BLink := ⟨fun _ => 0,_,_,δ.passes W.bundle_zero⟩
  refine ⟨_,p.on,?_⟩
  constructor
  · have q := laws.arr b z (f := fun i => (b.src i).zero 0)
      (.of_forall fun _ => ⟨rfl, rfl⟩)
    refine (laws.short p q ?_).mono
    filter_upwards [h] with i hi
    exact ⟨⟨hi.1.tgt, by rw [hi.2.epi.im, hi.1.tgt, Ob.ker_zero]⟩,
      hi.2.mono, by simp [Arr.Epi]⟩
  · have q := laws.arr z a (f := fun i => Ob.zero 0 (a.src i))
      (.of_forall fun _ => ⟨rfl, rfl⟩)
    refine (laws.short q p ?_).epi
    filter_upwards [h] with i hi
    exact ⟨⟨hi.1.src.symm, by rw [hi.2.mono.ker, Ob.im_zero]⟩,
      by simp [Arr.Mono, Ob.ker_zero], hi.2.epi⟩

include L δ
lemma limit_weight (hk : SaturationCard k) (h : Weight W k) : Weight V k where
  bundle := by
    obtain ⟨s,size,_,cov⟩ := h.bundle
    let R (x : ι → s) (A : V.C.Ob) : Prop :=
      ∃ a : L.BLink, a.tgt = A ∧ ∀ᶠ i in U,
        ∃ f : W.C.Arr, Arr.On f (a.src i) (x i).val ∧ f.Iso
    obtain ⟨t,ts,tt,tc⟩ := small_covered hk s size R
    refine ⟨t,ts,?_,?_⟩
    · intro A hA
      obtain ⟨_,a,rfl,_⟩ := tt _ hA
      exact (L.passLaw.typed a.pass).2.2.1
    · intro A hA
      obtain ⟨a,rfl⟩ := L.surj_tgt hA
      obtain ⟨x,hx⟩ : ∃ x : ι → s, ∀ᶠ i in U, ∃ f : W.C.Arr,
          Arr.On f (a.src i) (x i).val ∧ f.Iso := by
        refine Filter.Eventually.choice (l := U)
          (r := fun i x => ∃ f : W.C.Arr, Arr.On f (a.src i) (x : s).val ∧ f.Iso) ?_
        filter_upwards [(L.passLaw.typed a.pass).1.bundle] with i hi
        obtain ⟨B,sB,f⟩ := cov _ hi
        exact ⟨⟨B,sB⟩, f⟩
      obtain ⟨B,tB,b,rfl,hb⟩ := tc x ⟨_, a,rfl,hx⟩
      refine ⟨_,tB,pass_iso L δ a b ?_⟩
      filter_upwards [hx,hb] with i
      rintro ⟨f,o,hf⟩ ⟨g,p,hg⟩
      exact ⟨Arr.comp g.inv f, ⟨o.src, by simp [p.src]⟩,
        hg.inv.comp hf (by simp [o.tgt,p.tgt])⟩
  cut A hA := by
    obtain ⟨a,rfl⟩ := L.surj_tgt hA
    obtain ⟨d,hd⟩ : ∃ d : ι → k.out → W.G.Cut,
        ∀ᶠ i in U, Set.Iic (a.g.src i).full ⊆ Set.range (d i) := by
      refine Filter.Eventually.choice (l := U)
        (r := fun i di => Set.Iic (a.g.src i).full ⊆ Set.range di) ?_
      filter_upwards [(L.passLaw.typed a.pass).1.bundle, (L.passLaw.typed a.pass).2.1] with i hi he
      rw [← he]
      exact decoder _ (h.cut _ hi)
    obtain ⟨t,ts,_,tc⟩ := small_covered hk k.out (mk_out k).le
      (fun c X => a.g.cut (fun i => d i (c i)) = X)
    rw [(L.passLaw.typed a.pass).2.2.2]
    suffices Set.Iic a.g.tgt.full ⊆ t from (mk_subtype_mono this).trans ts
    intro X x
    obtain ⟨Y,y,p⟩ := a.g.cut_all x
    obtain ⟨c,hc⟩ := (hd.mono fun i h => h (y i)).choice
    have p' : a.g.cut (fun i => d i (c i)) = X := by
      rw [← p.eq, UPLink.cut, UPLink.cut]
      exact congrArg a.g.toLink.cut (up.data.cut_congr (hc.mono fun _ h => by rw [h]))
    obtain ⟨Z,tZ,eZ⟩ := tc c ⟨X,p'⟩
    rwa [← p', eZ]


end weight
end Conjectures.Bsd.RadcomC09C10.Ultra

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10 Conjectures.Bsd.RadcomMegaC11C13
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.SeedC03.Coh
variable {W V : Coh} [W.Core] [V.Core] {A : W.C.Ob}
namespace Strong
variable (F : W.Strong V)

lemma neutral_of (h : V.Neutral (F.c.ob A)) : W.Neutral A where
  bundle := F.bundle_iff.mp h.bundle
  eq := by rw [← F.d, h.eq, zero_mul]
  le {X} hx := by rw [← F.deg hx, zero_mul]; exact h.le (F.reg hx)

lemma H (h : W.Bundle A) : (V.D (F.c.ob A)).H = (W.D A).H := by
  funext t
  let p : Pens (Fin 0) W.G.Cut := ⟨fun _ => 0, fun _ => ⊥⟩
  have e := F.P_fin h p (-t) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  let z : Empty ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  rw [← Deg.P_reindex_equiv _ _ _ z, ← Deg.P_reindex_equiv _ p _ z,
    Pens.eq_empty ((p.map F.g.cut).reindex z), Pens.eq_empty (p.reindex z), Deg.P_empty, Deg.P_empty, neg_neg] at e
  exact e

lemma neutral (h : W.Neutral A) : V.Neutral (F.c.ob A) where
  bundle := F.bundle h.bundle
  eq := by rw [F.d, h.eq, zero_mul]
  le {X} hx := by
    rw [← sub_nonpos]
    refine ((F.bundle h.bundle).good.score_le_H 0 hx).trans ?_
    rw [F.H h.bundle]
    unfold Deg.H
    refine csSup_le ?_ ?_
    · exact Set.Nonempty.image _ ⟨_, h.bundle.reg_bot⟩
    · rintro _ ⟨Y, hy, rfl⟩
      exact sub_nonpos.mpr (h.semi.le hy)

lemma clear {X} (h : W.Clear A X) : V.Clear (F.c.ob A) (F.g.cut X) where
  toReg := F.reg h.reg
  neutral := F.neutral h.neutral
  eq := (F.deg h.reg).trans h.eq

lemma liftReg [W.Dense] [W.Trimmed] (ht : F.Trim) {X} (h : V.Reg (F.c.ob A) X) :
    ∃ Y, W.Reg A Y ∧ F.g.cut Y = X := by
  have := ht.equiv
  obtain ⟨T, t, rfl⟩ := h.lift
  obtain ⟨S, s, rfl⟩ := F.c.cut_surjT t
  exact ⟨_, (F.bundle_iff.mp h.bundle).reg_of_eq s rfl, (F.eta_cut S).symm⟩

end Strong
end Conjectures.Bsd.SeedC03.Coh

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.RadcomMegaC07C08.UPP (upSheet model instUPTensor)
open Conjectures.Bsd.DiagFirst
universe u
theorem bundles : UPBundleExists.{u} where
  exists_bundle U C _ _ _ _ _ _ := by
    letI : (upSheet U C).Tensor := instUPTensor
    exact ⟨{
      D := upSheet U C
      ab := inferInstance
      tensor := instUPTensor
      rect := instUPRectangle
      length := inferInstance
      ranked := inferInstance
      honestMeets := inferInstance
      data := (model U C).data
      fits_zero := fits_zero
      fits_one := fits_one
      fits_mul := fits_mul
      fits_plus := fits_plus
      ob_one := uob_one
      ob_mul := uob_mul
      ob_plus := uob_plus
      arr_mul := uarr_mul
      cut_mul := SpineP677.C10.Canonical.cut_product
    }⟩

theorem diagonal_limit [UPTheory] [LimitTheory.{u}] [DiagTheory.{u}]
    {ι : Type u} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] (W : Coh) [W.Core] :
    ∃ (V : Coh) (_ : V.Core) (up : UPBundle U (fun _ => W.G))
        (L : Ultra U (fun _ => W) V up), L.BundleLaws ∧ Nonempty (Const L) := by
  obtain ⟨up⟩ := bundles.exists_bundle U (fun _ => W.G)
  obtain ⟨V,c,⟨L⟩⟩ := LimitTheory.exists_limit U (fun _ => W) up
  exact ⟨V,c,up,L.toUltra,L.completeLaws.bundleLaws,DiagTheory.nonempty L (fun _ => idCohStrong W)⟩
end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed


namespace Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra
theorem Diag.returns [UPTheory] {ι : Type} {U : Ultrafilter ι}
    {W V : Conjectures.Bsd.SeedC03.Coh} [W.Core] [Conjectures.Bsd.RadcomC06Faithful.Monster W] [V.Core] {up : UPBundle U (fun _ => W.G)} {L : Ultra U (fun _ => W) V up} [L.BundleLaws] (δ : Const L) :
    Conjectures.Bsd.RadcomC06Faithful.Returns δ.toStrong := by
  obtain ⟨k,h⟩ := Conjectures.Bsd.RadcomC06Faithful.Monster.some (W := W)
  exact h.returns _ δ.strongSpect (L.limit_weight δ h.toSaturationCard h.weight)
end Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra
namespace Conjectures.Bsd.SeedC03.Coh.Pan
open Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
section
variable [UPTheory] {W : Coh} [W.Core] {U : Ultrafilter ℕ}
variable {V D : Coh} [V.Core] [D.Core] [D.Dense] [D.Trimmed]
variable {up : UPBundle U (fun _ => W.G)} {L : Ultra U (fun _ => W) V up} {δ : Const L}
variable (r : Return δ.toStrong D)
variable {T P : W.G.Ob} {x y : ℕ → W.G.Cut} {X Y : W.G.Cut}

private def rel (T : W.G.Ob) (x : ℕ → W.G.Cut) (X : W.G.Cut) : Prop :=
  ∃ X', X' ≤ (r.up.g.ob T).full ∧
    (δ.l T).Cut x (r.via.g.cut X') ∧ r.back.g.cut X' = X

private lemma rel_const (h : X ≤ T.full) :
    rel r T (fun _ => X) (r.roundtrip.g.cut X) :=
  ⟨r.up.g.cut X, r.up.g.cut_le_fullT h,
    by rw [r.out.g_cut]; exact δ.law.cut h,
    r.roundtrip_eq.g_cut X⟩

private lemma rel_inf :
    rel r T x X → rel r T y Y → rel r T (fun i => x i ⊓ y i) (X ⊓ Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a ⊓ b, inf_le_of_left_le ha, ?_, r.back.g.cut_infT ha hb⟩
  rw [r.via.g.cut_infT ha hb]
  exact hx.inf hy

private lemma rel_sup :
    rel r T x X → rel r T y Y → rel r T (fun i => x i ⊔ y i) (X ⊔ Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a ⊔ b, sup_le ha hb, ?_, r.back.g.cut_sup ..⟩
  rw [r.via.g.cut_sup]
  exact hx.sup hy

private lemma rel_mul :
    rel r T x X → rel r P y Y → rel r (T * P) (fun i => x i * y i) (X * Y) := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩
  refine ⟨a * b, ?_, ?_, r.back.g.cut_mul ..⟩
  · rw [r.up.g.ob_mulT]; exact Cut.mul_le_full ha hb
  rw [r.via.g.cut_mul]
  exact UPLink.Cut.mul (u := up) (F := L.g) (δ.law.mul T P) hx hy

private lemma rel_map {f} (hf : Arr.On f T P) :
    rel r T x X → rel r P (fun i => f.map (x i)) ((r.roundtrip.g.arr f).map X) := by
  rintro ⟨a, ha, hx, rfl⟩
  refine ⟨(r.up.g.arr f).map a, ?_, ?_, ?_⟩
  · have t := (r.up.g.arr f).map_le_full a
    simpa only [Sheet.Map.tgt_arr, hf.tgt] using t
  · have ty : a ≤ (r.up.g.arr f).src.full := by simpa only [Sheet.Map.src_arr, hf.src] using ha
    rw [r.via.g.cut_mapT ty, r.out.g_arr]
    exact (δ.law.arr hf).map hx
  · have ty : a ≤ (r.up.g.arr f).src.full := by simpa only [Sheet.Map.src_arr, hf.src] using ha
    rw [r.back.g.cut_mapT ty, r.roundtrip_eq.g_arr]

private lemma rel_comap {f} (hf : Arr.On f T P) :
    rel r P y Y → rel r T (fun i => f.comap (y i)) ((r.roundtrip.g.arr f).comap Y) := by
  rintro ⟨a, ha, hx, rfl⟩
  refine ⟨(r.up.g.arr f).comap a, ?_, ?_, ?_⟩
  · have t := (r.up.g.arr f).comap_le_full a
    simpa only [Sheet.Map.src_arr, hf.src] using t
  · have ty : a ≤ (r.up.g.arr f).tgt.full := by simpa only [Sheet.Map.tgt_arr, hf.tgt] using ha
    rw [r.via.g.cut_comapT ty, r.out.g_arr]
    exact (δ.law.arr hf).comap hx
  · have ty : a ≤ (r.up.g.arr f).tgt.full := by simpa only [Sheet.Map.tgt_arr, hf.tgt] using ha
    rw [r.back.g.cut_comapT ty, r.roundtrip_eq.g_arr]

private lemma rel_mono :
    rel r T x X → rel r T y Y → (∀ᶠ i in U, x i ≤ y i) → X ≤ Y := by
  rintro ⟨a, ha, hx, rfl⟩ ⟨b, hb, hy, rfl⟩ h
  apply r.back.g.cut_mono
  exact (r.via.g.cut_le_cutT ha hb).mp (hx.mono hy h)

private lemma rel_le :
    rel r T x X → X ≤ (r.roundtrip.g.ob T).full := by
  rintro ⟨a, ha, _, rfl⟩
  rw [← r.roundtrip_eq.g_ob]
  exact r.back.g.cut_le_fullT ha

private lemma rel_len :
    rel r T x X → Tendsto (fun i => Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (x i)) U (𝓝 (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X)) := by
  rintro ⟨a, ha, hx, rfl⟩
  rw [r.back.len_cut ha, ← r.via.len_cut ha]
  exact hx.conv

private lemma rel_cheap {A}
    (ha : W.Neutral A) (hc : W.Cheap A U x) (hx : ∀ᶠ i in U, x i ≤ (W.η.ob A).full) :
    ∃ X, rel r (W.η.ob A) x X ∧ W.Clear (r.roundtrip.c.ob A) X := by
  -- Upstairs (`V`) representative is clear by relaxation.
  let t := δ.l (W.η.ob A)
  have self {u : ℕ → W.G.Cut} (hu : ∀ᶠ i in U, u i ≤ (W.η.ob A).full) :
      t.Cut u (t.cut u) := ⟨by unfold t; rw [δ.law.src]; exact hu, rfl⟩
  have cl : V.Clear (δ.c.ob A) (t.cut x) := by
    obtain ⟨y, hy, hxy, hd⟩ := hc.approx ha
    have cy : t.Cut y (t.cut y) := self (.of_forall fun i => (hy i).le)
    have e := tendsto_nhds_unique ((self hx).distance cy) hxy
    obtain ⟨reg, nn⟩ := (L.passLaw.relax (δ.passes ha.bundle)).lower cy (.of_forall hy) hd
    rw [dist_eq_zero.mp e]
    exact reg.clear_of_nonneg (δ.neutral ha) nn
  -- Through trim (`D`), then back.
  rw [← r.out.c_ob] at cl
  obtain ⟨B, hB, e⟩ := r.via.liftReg r.trim cl.reg
  have cb : D.Clear (r.up.c.ob A) B :=
    ⟨hB, r.up.neutral ha, by rw [← r.via.deg hB, e, cl.eq]⟩
  refine ⟨_, ⟨B, ?_, ?_, rfl⟩, ?_⟩
  · rw [← r.up.eta_ob]
    exact hB.le
  · rw [e]
    exact self hx
  · rw [← r.roundtrip_eq.c_ob]
    exact r.back.clear cb

private lemma rel_spect {A B} {n : ℕ} {d : ℕ → W.G.Cut} {k k' : ℕ → Fin n → W.G.Cut} {s}
    {E} {K K' : Fin n → W.G.Cut} {S}
    (ha : W.Bundle A) (hb : W.Bundle B)
    (hd : rel r (W.η.ob A * W.η.ob B) d E)
    (hk : ∀ j, rel r (W.η.ob A) (fun i => k i j) (K j))
    (hk' : ∀ j, rel r (W.η.ob A) (fun i => k' i j) (K' j))
    (hs : Tendsto s U (𝓝 S))
    (h : ∀ᶠ i in U, SpectBound (W.η.ob A) (W.η.ob B) (d i) (k i) (k' i) (s i)) :
    SpectBound (r.roundtrip.g.ob (W.η.ob A)) (r.roundtrip.g.ob (W.η.ob B)) E K K' S := by
  obtain ⟨a, hda, cda, rfl⟩ := hd
  choose b hb₁ cb eb using hk
  choose b' hb₂ cb' eb' using hk'
  have lift := r.spect (r.up.bundle ha) (r.up.bundle hb)
  rw [r.up.eta_ob, r.up.eta_ob] at lift
  rw [← r.roundtrip_eq.g_ob, ← r.roundtrip_eq.g_ob,
    ← funext eb, ← funext eb']
  apply lift (K := b) (K' := b')
  rw [r.up.g.ob_mulT] at hda
  apply SpectBound.reflect r.via.g hda hb₁ hb₂
  rw [r.out.g_ob, r.out.g_ob]
  rw [← δ.law.tgt, ← δ.law.tgt]
  refine @UPLink.spect_limit ℕ _ _ U (fun _ => W.G) _ _ _ _ _ _ up V.G
    L.g L.pp _ _ _ L.sym (by infer_instance) L.lp L.isEquiv.toEmbeds.toCutSurj L.isEquiv.toEssSurj
    n d k k' _ _ _ _ _ _ (δ.law.mul (W.η.ob A) (W.η.ob B)) cda cb cb' s S hs ?_
  rw [δ.law.src, δ.law.src]
  exact h

private def fromReturn : Pan W U where
  ret := r.roundtrip
  Rep := rel r
  const := rel_const r
  inf := rel_inf r
  sup := rel_sup r
  mul := rel_mul r
  map := rel_map r
  comap := rel_comap r
  mono := rel_mono r
  le := rel_le r
  len := rel_len r
  cheap := rel_cheap r
  spect := rel_spect r

end


theorem of_power [UPTheory]
    (power : ∀ [UPTheory] (U : Ultrafilter ℕ) [FreeUl U] (W : Coh) [W.Core] [Monster W],
      ∃ (V : Coh) (_ : V.Core) (up : UPBundle U (fun _ => W.G))
        (L : Ultra U (fun _ => W) V up), L.BundleLaws ∧ Nonempty (Const L)) : Theory where
  exists_pan W _ _ U _ _ h := by
    have : FreeUl U := ⟨Conjectures.Bsd.C08Opt.FreeUl.exists_tendsto (U := U)⟩
    obtain ⟨V,_,up,L,laws,⟨δ⟩⟩ := power U W
    obtain ⟨_,_,_,_,r,hr⟩ := δ.returns h
    exact ⟨fromReturn r,hr⟩

end Conjectures.Bsd.SeedC03.Coh.Pan

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomMegaC11C13 (UPBundleExists)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Ultra (Const idCohStrong)
open Conjectures.Bsd.RadcomMegaC09C10.Coh.Limit (DiagTheory)
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

namespace Conjectures.Bsd.RadcomC09C10
open Sheet.Map
variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet}
  [∀ i, (C i).Ab] [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle]
  [∀ i, (C i).Length] [∀ i, (C i).Ranked] [∀ i, (C i).ProductLength]
  {u : UPBundle U C} {E : Sheet} {F : u.D.Map E} [F.PP]

namespace UPLink
variable [F.Total] [E.Length] [F.LengthPreserving]
lemma of_object (F : u.D.Map E) [F.Total] {X : ∀ i, (C i).Ob} (x : UP.Fits U X) :
    ∃ l : UPLink u F, l.src = X :=
  ⟨⟨X,_,x,F.dom_all _,(F.ob (u.data.ob X)).id,⟨rfl,rfl⟩,Ob.iso_id _⟩,rfl⟩

lemma make_mul [E.Tensor] [F.Sym] (l m : UPLink u F) :
    ∃ n : UPLink u F, l.IsMul m n := by
  let z := l.toLink * m.toLink
  have h : Sheet.Arr.On z.iso (F.ob (u.data.ob fun i => l.src i * m.src i)) (l.tgt * m.tgt) := by
    rw [u.ob_mul l.fits m.fits]
    exact z.iso_on
  exact ⟨⟨_,_,u.fits_mul l.fits m.fits,F.dom_all _,z.iso,h,z.isIso⟩,rfl,rfl,rfl⟩

lemma Arr.conv {l m : UPLink u F} {f : ∀ i, (C i).Arr} {g : E.Arr}
    (h : l.Arr m f g) :
    Tendsto (fun i => len (f i)) U (𝓝 (len g)) := by
  rw [← h.rep, Link.len_arr _ _ h.typed]
  have a := u.data.cut_len (UP.FitsCut.mono (.full h.fitted.tgt)
    (.of_forall fun i => (f i).im_le_full))
  have b : u.data.cut (fun i => (f i).im) = (u.data.arr f).im := by
    unfold Sheet.Arr.im
    rw [u.data.cut_map h.fitted (.full h.fitted.src), u.data.cut_full h.fitted.src,
      u.data.src_arr]
  rw [b] at a
  exact a

end UPLink
end Conjectures.Bsd.RadcomC09C10

namespace Conjectures.Bsd.RadcomC09C10.Ultra
variable {ι : Type} {U : Ultrafilter ι} {W V : Coh} [W.Core] [V.Core]
  [UPTheory] {up : UPBundle U (fun _ => W.G)} (L : Ultra U (fun _ => W) V up) [L.BundleLaws] {X : ι → W.C.Ob}

lemma pass_one_rank (n : ∀ i, W.Neutral (X i)) (w : ∀ i, W.r (X i) = 1) :
    ∃ (Y : V.C.Ob) (y : UPLink up L.g),
      L.Pass X y Y ∧ V.Neutral Y ∧ V.r Y = 1 := by
  have fit : UP.Fits U (C := fun _ => W.G) (fun i => W.η.ob (X i)) :=
    ⟨1,.of_forall fun i => (w i).le⟩
  obtain ⟨y,e⟩ := UPLink.of_object (u := up) L.g fit
  have a : Adm U (fun _ => W) X := by
    refine ⟨.of_forall fun i => (n i).bundle, ⟨1,.of_forall fun i => ?_⟩, ?_⟩
    · simp [(n i).slope_eq,w i,SLaw.mass_scale _ zero_le_one]
    intro ε he
    refine ⟨0,.of_forall fun i => ?_⟩
    simp [(n i).slope_eq,w i,SLaw.call_scale _ zero_le_one,SLaw.put_scale _ zero_le_one, he.le]
  obtain ⟨Y,p⟩ := L.passLaw.exists_pass a y (.of_forall fun i => by rw [e])
  have t := L.passLaw.typed p
  have laws : L.BundleLaws := inferInstance
  have d : V.d Y = 0 := tendsto_nhds_unique (laws.d ⟨X,Y,y,p⟩)
    (tendsto_const_nhds.congr fun i => (n i).eq.symm)
  refine ⟨Y,y,p,⟨t.2.2.1, by rw [d, zero_mul], ?_⟩, ?_⟩
  · intro Z hZ
    obtain ⟨x,hx⟩ := (L.passLaw.relax p).upper hZ
    rw [zero_mul]
    exact le_of_tendsto hx.lim (hx.ev.mono fun i hi => (n i).le hi)
  · unfold Coh.r
    rw [t.2.2.2]
    change y.toLink.tgt.rk = _
    rw [y.toLink.rk_tgt]
    change (up.data.ob y.src).rk = _
    rw [e]
    exact tendsto_nhds_unique (up.rk fit)
      (tendsto_const_nhds.congr fun i => (w i).symm)

lemma pass_absorbs (δ : Const L)
    {A : W.C.Ob} (a : W.Neutral A) (aw : W.r A = 1)
    {Y : V.C.Ob} {y : UPLink up L.g} (p : L.Pass X y Y)
    (yn : V.Neutral Y) (yw : V.r Y = 1)
    {s : ι → ℝ} (hs : Tendsto s U (𝓝 1))
    (h : ∀ᶠ i in U, ∃ f : W.C.Arr, Arr.On f (A * X i) (X i) ∧ len (W.η.arr f) = s i) :
    ∃ g : V.C.Arr, Arr.On g (δ.c.ob A * Y) Y ∧ g.Iso := by
  obtain ⟨f,hf⟩ := h.choice
  obtain ⟨z,mul⟩ := UPLink.make_mul (F := L.g) (δ.l (W.η.ob A)) y
  let b : L.BLink := ⟨X,Y,y,p⟩
  let c : L.BLink := ⟨fun i => A * X i,δ.c.ob A * Y,z,
    L.passLaw.pass_mul z (δ.passes a.bundle) p mul⟩
  have laws : L.BundleLaws := inferInstance
  have t := laws.arr c b (f := f) (hf.mono fun _ u => u.1)
  let g := c.arr b f
  have l : len (V.η.arr g) = 1 :=
    tendsto_nhds_unique t.eta.conv (hs.congr' (hf.mono fun _ e => e.2.symm))
  have o : Arr.On g (δ.c.ob A * Y) Y := t.on
  have ge : (V.η.arr g).Iso := by
    constructor
    · apply Arr.mono_iff_len.mpr
      rw [l,V.η.src_arr,o.src]
      change 1 = V.r _
      rw [V.r_mul, δ.toStrong.r, aw, yw, mul_one]
    · apply Arr.epi_iff_len.mpr
      rw [l,V.η.tgt_arr,o.tgt]
      exact yw.symm
  have bn := (δ.toStrong.neutral a).mul yn
  exact ⟨g,o,V.iso_of_mono o ((bn.bundle.mono_iff o.src).mp ge.mono) ge.epi
    (by rw [yn.eq,bn.eq])⟩
end Conjectures.Bsd.RadcomC09C10.Ultra

end

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful
open Filter Topology
open scoped Classical

open Conjectures.Bsd.RadcomMegaC07C08 (cohN cohNuEta pullCharge_apply pp_cut_full pp_cut_im)
open Conjectures.Bsd.RadcomMegaC07C08.Narrow (widenArr)
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC07
namespace Conjectures.Bsd.SpineP677.C09.Raw.Masks

namespace FiniteApproximation
open Ob Arr
variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle] [C.ProductLength]
private theorem powers {X : C.Ob} (hX : X.rk = 1) (Z : C.Ob) (n : ℕ) :
    ∃ B : C.Ob, B.rk = n * Z.rk ∧ ∃ f, Arr.On f (Z.plus (X * B)) B ∧ len f = B.rk := by
  induction n with
  | zero => exact ⟨0, by simp [Ob.rk_zero], Ob.zero (Z.plus (X * 0)) 0, ⟨rfl,rfl⟩, by simp [Ob.rk_zero]⟩
  | succ n ih =>
    obtain ⟨B,hB,f,hf,h⟩ := ih
    refine ⟨Z.plus (X * B), ?_, Z.id.plus (X.id * f), (show Arr.On Z.id Z Z from ⟨rfl,rfl⟩).plus ((show Arr.On X.id X X from ⟨rfl,rfl⟩).mul hf), ?_⟩
    · rw [Ob.rk_plus, Ob.rk_mul, hX, hB, Nat.cast_succ]
      ring
    · rw [Arr.len_plus, Arr.len_mul, Ob.len_id, Ob.len_id, h, Ob.rk_plus, Ob.rk_mul]

/-- Approximately absorbing via an arrow of given image rank. -/
private def Weak (X U : C.Ob) (r : ℝ) :=
  ∃ f, Arr.On f (X * U) U ∧ len f = r

variable (supply : ∀ r : ℝ, 0 < r → ∃ X : C.Ob, X.rk = r)

include supply in
private theorem single {X : C.Ob} (hX : X.rk = 1) (n : ℕ) :
    ∃ U : C.Ob, U.rk = 1 ∧ Weak X U (1 - ((n:ℝ)+1)⁻¹) := by
  obtain ⟨Z,hZ⟩ := supply (((n:ℝ)+1)⁻¹) (by positivity)
  obtain ⟨B,hB,f,hf,h⟩ := powers hX Z n
  refine ⟨Z.plus (X * B), ?_, Arr.comp (Z.inr (X * B)) (X.id * f), (show Arr.On (Z.inr (X * B)) (X * B) (Z.plus (X * B)) from ⟨rfl,rfl⟩).comp ((show Arr.On X.id X X from ⟨rfl,rfl⟩).mul hf), ?_⟩
  · rw [Ob.rk_plus, Ob.rk_mul, hX, hB, hZ]
    field_simp
    ring
  · rw [(Ob.mono_inr (X := Z) (Y := X * B)).len_comp (by rw [tgt_mul, tgt_id, hf.tgt]; rfl), Arr.len_mul, Ob.len_id, h, hX, hB, hZ]
    field_simp
    ring

private theorem Weak.right {X U V : C.Ob} {r : ℝ}
    (h : Weak X U r) (hr : V.rk = 1) : Weak X (U * V) r := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨f * V.id, ?_, ?_⟩
  · rw [← mul_assoc]
    exact hf.mul (show Arr.On V.id V V from ⟨rfl,rfl⟩)
  · rw [Arr.len_mul, Ob.len_id, e, hr, mul_one]

private theorem Weak.left {X U V : C.Ob} {r : ℝ}
    (h : Weak X U r) (hr : V.rk = 1) : Weak X (V * U) r := by
  obtain ⟨f,hf,e⟩ := h.right hr
  have h0 := (show Arr.On X.id X X from ⟨rfl,rfl⟩).mul (V.swap_on U)
  refine ⟨Arr.comp (U.swap V) (Arr.comp f (X.id * V.swap U)),
    (U.swap_on V).comp (hf.comp h0), ?_⟩
  have i : (X.id * (V.swap U)).Iso := by
    have t := V.iso_swap U
    constructor
    · apply mono_of_left_inv (g := X.id * (V.swap U).inv)
      rw [← comp_mul_comp, t.inv_comp, src_mul, id_mul, id_comp]
      all_goals simp
    · apply epi_of_right_inv (g := X.id * (V.swap U).inv)
      rw [← comp_mul_comp, t.comp_inv, tgt_mul, id_mul, id_comp]
      all_goals simp
  rw [(U.iso_swap _).mono.len_comp (by rw [(hf.comp h0).tgt, (U.swap_on V).src]), i.epi.len_comp (by rw [hf.src, h0.tgt]), e]

include supply in
private theorem simultaneous {ι : Type} (X : ι → C.Ob) (hX : ∀ i, (X i).rk = 1)
    (n : ℕ) (s : Finset ι) :
    ∃ U : C.Ob, U.rk = 1 ∧ ∀ i ∈ s, Weak (X i) U (1 - ((n:ℝ)+1)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, Ob.rk_one, by simp⟩
  | insert i s _ ih =>
    obtain ⟨U,hu,f⟩ := ih
    obtain ⟨V,hv,g⟩ := single supply (hX i) n
    refine ⟨U * V, by rw [Ob.rk_mul, hu, hv, one_mul], ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact g.left hu
    · exact (f j hj).right hv



variable {W : Coh} [W.Core] {G : QGroup}
theorem widen_rank (A : (cohN W).Ob) :
    W.r A.val = A.rk := by
  change (W.η.ob A.val).rk =
    Conjectures.Bsd.RadcomMegaC07C08.pullCharge (cohNuEta W) (Length.charge W.G) A.full
  rw [pullCharge_apply _ _ (X := A) le_rfl, pp_cut_full]
  rfl

theorem widen_length (f : (cohN W).Arr) :
    len (W.η.arr (widenArr f)) = len f := by
  change len ((cohNuEta W).arr f).im =
    Conjectures.Bsd.RadcomMegaC07C08.pullCharge (cohNuEta W) (Length.charge W.G) f.im
  rw [pullCharge_apply _ _ f.im_le_full, pp_cut_im]
  rfl

theorem approx (R : Rotor W G) [HasTapes R] (A : ℕ → W.C.Ob)
    (n : ∀ i, W.Neutral (A i)) (w : ∀ i, W.r (A i) = 1) :
    ∃ X : ℕ → W.C.Ob, (∀ j, W.Neutral (X j)) ∧ (∀ j, W.r (X j) = 1) ∧
      ∀ i, ∀ᶠ j in atTop, ∃ f : W.C.Arr, Arr.On f (A i * X j) (X j) ∧
        len (W.η.arr f) = 1 - ((j:ℝ)+1)⁻¹ := by
  have supply (r : ℝ) (hr : 0 < r) : ∃ S : (cohN W).Ob, S.rk = r := by
    refine ⟨⟨_, (Rotor.tape_normal R r).neutral⟩, ?_⟩
    refine (widen_rank (W := W) ⟨_, (Rotor.tape_normal R r).neutral⟩).symm.trans ?_
    exact (Rotor.tape_normal R r).rank_eq.trans (Rotor.tape_width_of_nonneg R hr.le)
  let B (i : ℕ) : (cohN W).Ob := ⟨A i,n i⟩
  have wB i : (B i).rk = 1 := (widen_rank (B i)).symm.trans (w i)
  choose X hX h using fun j => simultaneous supply B wB j (Finset.range j)
  refine ⟨fun j => (X j).val, fun j => (X j).property, fun j =>
    (widen_rank (X j)).trans (hX j), fun i => ?_⟩
  filter_upwards [eventually_gt_atTop i] with j hj
  obtain ⟨f,o,e⟩ := h j i (Finset.mem_range.mpr hj)
  exact ⟨widenArr f,⟨congrArg (fun X : (cohN W).Ob => X.val) o.src,
    congrArg (fun X : (cohN W).Ob => X.val) o.tgt⟩,(widen_length f).trans e⟩

end FiniteApproximation

open FiniteApproximation
variable {W V D : Coh} [W.Core] [V.Core] [D.Core] [D.Dense] [D.Trimmed]
    {F : W.Strong V}

theorem return_absorber (r : Return F D) {A : ℕ → W.C.Ob}
    (fix : ∀ i, r.roundtrip.c.ob (A i) = A i)
    (ha : ∀ i, W.Neutral (A i))
    (Y : V.C.Ob) (n : V.Neutral Y) (w : V.r Y = 1)
    (iso : ∀ i, ∃ g : V.C.Arr, Arr.On g (F.c.ob (A i) * Y) Y ∧ g.Iso) :
    ∃ B : W.C.Ob, let X := B.tag 0
      W.Neutral X ∧ W.r X = 1 ∧ ∀ i, ∃ f, W.Isom (A i * X) X f := by
  obtain ⟨Z,rfl⟩ := r.trim.surj Y
  have nz := r.via.neutral_of n
  have nb := r.back.neutral nz
  have wb : W.r (r.back.c.ob Z) = 1 := (r.back.r Z).trans ((r.via.r Z).symm.trans w)
  have tag := W.isom_enter nb.bundle 0
  refine ⟨r.back.c.ob Z, nb.of_iso (Tag.enter_on ..) (Tag.enter_iso ..),
    tag.r.symm.trans wb, fun i => ?_⟩
  obtain ⟨g,og,ig⟩ := iso i
  rw [← r.out.c_ob, ← r.via.c.ob_mulT] at og
  have := r.trim.equiv
  obtain ⟨f,of',rfl⟩ := r.via.c.arr_surjT og
  have it := r.back.c.iso_arrT ((r.via.c.iso_arr_iffT f).mp ig)
  have t := r.back.c.arr_on of'
  rw [r.back.c.ob_mulT, r.roundtrip_eq.c_ob, fix i] at t
  have e := W.isom_eta ((ha i).bundle.mul nb.bundle) t it
  exact ⟨_, (tag.comp e).comp ((W.isom_id (ha i).bundle).mul tag.inv)⟩
end Conjectures.Bsd.SpineP677.C09.Raw.Masks

end
