import Conjectures.Bsd.PortNeutralUnitary.A09

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open Filter OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Limit.Admissible.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter Topology
variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh}
variable {A B : ∀ i, (W i).C.Ob}
namespace Adm
variable [∀ i, (W i).Metric]

theorem bdd_r (h : Adm U W A) : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r := by
  obtain ⟨r, hr⟩ := h.ui.mass
  refine ⟨r, ?_⟩
  filter_upwards [hr,h.bundle] with i hi hb using hb.slope_mass ▸ hi

theorem fits (h : Adm U W A) : UP.Fits U (fun i => (W i).η.ob (A i)) :=
  h.bdd_r

theorem bdd_d (h : Adm U W A) : ∃ d, ∀ᶠ i in U, |(W i).d (A i)| ≤ d := by
  obtain ⟨d, hd⟩ := h.ui.moment
  refine ⟨d, ?_⟩
  filter_upwards [hd,h.bundle] with i hi hb using hb.slope_moment ▸ hi

theorem of_semi {x : ι → ℝ} (h : ∀ᶠ i in U, (W i).Semi (A i) (x i))
    (rank : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r)
    (slope : ∃ C, ∀ᶠ i in U, |x i| ≤ C) :
    Adm U W A :=
  ⟨h.mono (fun _ hi => hi.bundle),
   ((SLaw.UI.dirac slope.choose_spec).scale rank.choose_spec).congr
    (h.mono fun _ hi => hi.slope_eq.symm)⟩

theorem of_neutral (h : ∀ᶠ i in U, (W i).Neutral (A i))
    (rank : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r) :
    Adm U W A :=
  of_semi (x := fun _ => 0) h rank ⟨0, .of_forall fun _ => by simp⟩

omit [∀ i, (W i).Metric] in
theorem mul [∀ i, (W i).TensorCompat] (ha : Adm U W A) (hb : Adm U W B) :
    Adm U W (A * B) :=
  ⟨(ha.bundle.and hb.bundle).mono (fun _ h => h.1.mul h.2),
   (ha.ui.mul hb.ui).congr ((ha.bundle.and hb.bundle).mono fun i h =>
    ((W i).slope_mul h.1 h.2).symm)⟩

theorem one (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Metric]
    [∀ i, (W i).TensorCompat] :
    Adm U W 1 :=
  of_neutral (.of_forall fun i => (W i).neutral_one)
    ⟨1, .of_forall fun i => (W i).r_one.le⟩

theorem zero (U : Ultrafilter ι) (W : ι → Coh) [∀ i, (W i).Metric] :
    Adm U W 0 := by
  refine ⟨.of_forall (fun i => (W i).bundle_zero), (SLaw.UI.const 0 _).congr (.of_forall fun i => ?_)⟩
  exact ((SLaw.mass_eq_zero _).mp ((W i).bundle_zero.slope_mass.trans (W i).r_zero)).symm

omit [∀ i, (W i).Metric] in
theorem const (U : Ultrafilter ι) {V : Coh} {C : V.C.Ob} (h : V.Bundle C) :
    Adm U (fun _ => V) (fun _ => C) :=
  ⟨.of_forall (fun _ => h), SLaw.UI.const (V.slope _) _⟩
end Adm
namespace Ultra
variable [Small.{1} ι] [UPTheory] {V : Coh} (L : Ultra U W V)
section
variable [∀ i, (W i).Metric]

def bLink (h : Adm U W A) : L.BLink :=
  L.mkBLink h (L.g.upLink h.fits) (.of_forall fun _ => rfl)

@[simp] theorem bLink_src (h : Adm U W A) : (L.bLink h).src = A := rfl

@[simp] theorem bLink_g (h : Adm U W A) : (L.bLink h).g = L.g.upLink h.fits := rfl

theorem surj_src (h : Adm U W A) : ∃ a : L.BLink, a.src = A :=
  ⟨L.bLink h, rfl⟩
open Classical in
def raw (A : ∀ i, (W i).C.Ob) : L.BLink :=
  if h : Adm U W A then L.bLink h else 0

theorem raw_eq (h : Adm U W A) : L.raw A = L.bLink h := dite_eq_left h

theorem raw_src (h : Adm U W A) : (L.raw A).src = A := by rw [L.raw_eq h, bLink_src]

theorem raw_g (h : Adm U W A) : (L.raw A).g = L.g.upLink h.fits := by rw [L.raw_eq h, bLink_g]
end
namespace BLink
variable {L} [L.BundleLaws] (a : L.BLink)

theorem lower {x : ι → ℝ} {t : ℝ}
    (h : ∀ᶠ i in U, ((W i).slope (a.src i)).Lower (x i))
    (lim : Tendsto x U (𝓝 t)) :
    (V.slope a.tgt).Lower t :=
  SLaw.lower_of_tendsto a.slope lim h

theorem upper {x : ι → ℝ} {t : ℝ}
    (h : ∀ᶠ i in U, ((W i).slope (a.src i)).Upper (x i))
    (lim : Tendsto x U (𝓝 t)) :
    (V.slope a.tgt).Upper t :=
  SLaw.upper_of_tendsto a.slope lim h
variable [∀ i, (W i).Metric] [V.Metric]

theorem semi {x : ι → ℝ} {t : ℝ}
    (h : ∀ᶠ i in U, (W i).Semi (a.src i) (x i))
    (lim : Tendsto x U (𝓝 t)) :
    V.Semi a.tgt t :=
  a.bundle_tgt.semi_iff.mpr
    ⟨a.lower (h.mono fun _ hi => hi.lower) lim,
      a.upper (h.mono fun _ hi => hi.upper) lim⟩

theorem neutral (h : ∀ᶠ i in U, (W i).Neutral (a.src i)) : V.Neutral a.tgt :=
  a.semi h tendsto_const_nhds
end BLink
end Ultra
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Slope.SlopeTail.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Deg.FullOn
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
variable {L : Type*} [ValLat L] [OrderBot L] [LenZero L]
variable {D E : Deg L ℝ} [MetricSpace L] [DistRank L] [IicComplete L]
variable {u v : L}
namespace FullOn
variable (h : D.FullOn u)
include h

theorem Ici (t) : D.slope.μ.real (Ici t) = len (D.hi t) :=
  tendsto_nhds_unique (D.slope.call_secant_left t)
    (by simp only [h.call]; exact h.H_secant_left t)

theorem Ioi (t) : D.slope.μ.real (Ioi t) = len (D.lo t) :=
  tendsto_nhds_unique (D.slope.call_secant_right t)
    (by simp only [h.call]; exact h.H_secant_right t)

theorem upper_iff_lo {t} : D.slope.Upper t ↔ D.lo t = ⊥ := by
  rw [SLaw.upper_iff, h.call, h.H_zero_iff]

theorem lower_iff_hi {t} : D.slope.Lower t ↔ D.hi t = u := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, h.H_eq_score_iff]
end FullOn

theorem Increment.tail {a b : ℝ} (i : D.Increment E a b)
    (h : D.FullOn u) (k : E.FullOn v) :
    (D.slope.shift a).TailLE E.slope ∧ E.slope.TailLE (D.slope.shift b) := by
  constructor
  · intro t; rw [SLaw.Ici_shift, h.Ici, k.Ici]
    exact len_mono (by simpa using (i.hi h.toGood k.toGood (t - a)).1)
  · intro t; rw [SLaw.Ici_shift, h.Ici, k.Ici]
    exact len_mono (by simpa using (i.hi h.toGood k.toGood (t - b)).2)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- C03.Slope.Functorial.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Bundle
open Conjectures.Bsd.SeedC03.Coh.Integral
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}
namespace Bundle
variable (h : W.Bundle A)
include h

theorem reg_hi (t) : W.Reg A (W.hi A t) := h.good.hi_reg t

theorem reg_lo (t) : W.Reg A (W.lo A t) := h.good.lo_reg t

theorem hi_le_full (t) : W.hi A t ≤ (W.η.ob A).full := (h.reg_hi t).le

theorem lo_le_full (t) : W.lo A t ≤ (W.η.ob A).full := (h.reg_lo t).le

theorem slope_Ici (t) : (W.slope A).μ.real (Set.Ici t) = len (W.hi A t) := h.fullOn.Ici t

theorem slope_Ioi (t) : (W.slope A).μ.real (Set.Ioi t) = len (W.lo A t) := h.fullOn.Ioi t

theorem lower_iff_hi : (W.slope A).Lower t ↔ W.hi A t = (W.η.ob A).full :=
  h.fullOn.lower_iff_hi

theorem upper_iff_lo : (W.slope A).Upper t ↔ W.lo A t = ⊥ :=
  h.fullOn.upper_iff_lo
end Bundle
namespace Integral
variable {f : W.G.Arr} (i : W.Integral A B f)
include i

omit [W.Metric] in
theorem score_le (hx : W.Reg A X) (hy : W.Reg B Y) (t) :
    (W.D A).score t X + (W.D B).score t Y ≤
      (W.D A).score t (X ⊓ f.comap Y) + (W.D B).score t (Y ⊔ f.map X) := by
  have e := f.gap_map ((show X ≤ f.src.full by rw [i.on.src]; exact hx.le)) Y
  rw [gap_eq_sup, sup_comm, gap_eq] at e
  obtain ⟨g,hg,rfl⟩ := i.lift
  simp only [Deg.score, D_deg]
  linear_combination W.map_supermod hg hx hy + t * e

theorem opt (hx : (W.D A).Opt t X) (hy : (W.D B).Opt t Y) :
    (W.D A).Opt t (X ⊓ f.comap Y) ∧ (W.D B).Opt t (Y ⊔ f.map X) := by
  have x : W.Reg A X := hx.1
  have y : W.Reg B Y := hy.1
  have p := i.score_le x y t
  rw [hx.2, hy.2] at p
  obtain ⟨g,hg,rfl⟩ := i.lift
  have k := x.inf (y.comap i.left hg)
  have l := y.sup (x.map i.right hg)
  have p1 := i.left.good.score_le_H t k
  have p2 := i.right.good.score_le_H t l
  exact ⟨⟨k, by linarith⟩,⟨l, by linarith⟩⟩

theorem map_hi (t) : f.map (W.hi A t) ≤ W.hi B t :=
  le_sup_right.trans (i.right.good.le_hi
    (i.opt (i.left.good.hi_opt t) (i.right.good.hi_opt t)).2)

theorem lo_le_comap (t) : W.lo A t ≤ f.comap (W.lo B t) :=
  (i.left.good.lo_le
    (i.opt (i.left.good.lo_opt t) (i.right.good.lo_opt t)).1).trans inf_le_right

theorem map_lo (t) : f.map (W.lo A t) ≤ W.lo B t :=
  Arr.map_le_iff_inf_le_comap.mpr (inf_le_left.trans (i.lo_le_comap t))

theorem tailLE (m : f.Mono) : (W.slope A).TailLE (W.slope B) := by
  intro t
  rw [i.left.slope_Ici, i.right.slope_Ici, ← m.len_map]
  · exact len_mono (i.map_hi t)
  · rw [i.on.src]; exact i.left.hi_le_full t

theorem upper (m : f.Mono) (h : (W.slope B).Upper t) : (W.slope A).Upper t := by
  rw [i.right.upper_iff_lo] at h
  rw [i.left.upper_iff_lo]
  have k := i.lo_le_comap t
  rwa [h, Arr.comap_bot, m.ker, le_bot_iff] at k

theorem lower (e : f.Epi) (h : (W.slope A).Lower t) : (W.slope B).Lower t := by
  rw [i.left.lower_iff_hi] at h
  rw [i.right.lower_iff_hi]
  have k := i.map_hi t
  rw [h, Arr.map_full i.on.src, e.im, i.on.tgt] at k
  exact le_antisymm (i.right.hi_le_full t) k

theorem zero (ha : (W.slope A).Lower t) (hb : (W.slope B).Upper s) (lt : s < t) :
    f = (W.η.ob A).zero (W.η.ob B) := by
  have k := (i.map_hi t).trans (i.right.good.lo_hi lt)
  change f.map (W.hi A t) ≤ W.lo B s at k
  rw [i.left.lower_iff_hi.mp ha, i.right.upper_iff_lo.mp hb, Arr.map_full i.on.src] at k
  exact (Arr.eq_zero_iff_im i.on).mpr (le_bot_iff.mp k)
end Integral

variable (W) in
theorem bundle_arr_zero (h : W.Bundle A) (k : W.Bundle B)
    (ha : (W.slope A).Lower t) (hb : (W.slope B).Upper s) (lt : s < t)
    {f} (hf : (Sheet.Arr.On f A B)) : f = A.zero B := by
  apply k.ext hf (by exact Arr.on_iff.mpr ⟨Ob.src_zero A B, Ob.tgt_zero A B⟩)
  rw [W.η.arr_zeroT]
  exact (W.integral_eta h k hf).zero ha hb lt

theorem Below.hi (h : W.Below A B) (t) : W.hi A t ≤ W.hi B t := by
  have p := h.map_hi t
  rwa [Ob.map_id, inf_eq_left.mpr (h.left.hi_le_full t)] at p

theorem Below.lo (h : W.Below A B) (t) : W.lo A t ≤ W.lo B t := by
  have p := h.map_lo t
  rwa [Ob.map_id, inf_eq_left.mpr (h.left.lo_le_full t)] at p

theorem Below.tailLE (h : W.Below A B) : (W.slope A).TailLE (W.slope B) :=
  h.toIntegral.tailLE (by exact Arr.Iso.mono (Ob.iso_id (W.η.ob A)))
namespace Isom
variable {f : W.G.Arr} (i : W.Isom A B f)
include i

theorem slope_eq : W.slope A = W.slope B :=
  (i.tailLE i.iso.mono).antisymm (i.inv.tailLE i.inv.iso.mono)

theorem map_hi_eq (t) : f.map (W.hi A t) = W.hi B t := by
  apply eq_of_len_eq (i.map_hi t)
  rw [i.iso.mono.len_map, ← i.left.slope_Ici, ← i.right.slope_Ici, i.slope_eq]
  rw [i.on.src]; exact i.left.hi_le_full t

theorem map_lo_eq (t) : f.map (W.lo A t) = W.lo B t := by
  apply eq_of_len_eq (i.map_lo t)
  rw [i.iso.mono.len_map, ← i.left.slope_Ioi, ← i.right.slope_Ioi, i.slope_eq]
  rw [i.on.src]; exact i.left.lo_le_full t
end Isom

variable (W) in
theorem slope_iso (h : W.Bundle A) {f} (hf : (Sheet.Arr.On f A B)) (i : f.Iso) :
    W.slope A = W.slope B :=
  (W.isom_eta h hf i).slope_eq
variable [W.Strict]

omit [W.Metric] in
private theorem plus_cut (P : W.C.Ob → W.G.Cut)
    (hle : ∀ {A}, W.Bundle A → P A ≤ (W.η.ob A).full)
    (mono : ∀ {A B f}, W.Integral A B f → f.map (P A) ≤ P B)
    (ha : W.Bundle A) (hb : W.Bundle B) :
    P ((Sheet.HasPlus.plus A B)) = (W.η.ob A).box (W.η.ob B) (P A) (P B) := by
  have k := ha.plus hb
  have aux {A B} (h : W.Bundle A) (l : W.Bundle B) {f}
      (hf : (Sheet.Arr.On f A B)) : (W.η.arr f).map (P A) ≤ P B :=
    mono (W.integral_eta h l hf)
  apply le_antisymm
  · apply (Ob.le_box_iff (by rw [← W.η.ob_plusT]; exact hle k)).mpr
    rw [← W.η.arr_fstT, ← W.η.arr_sndT]
    exact ⟨aux k ha (by exact Arr.on_iff.mpr ⟨Ob.src_fstP A B, Ob.tgt_fst A B⟩), aux k hb (by exact Arr.on_iff.mpr ⟨Ob.src_sndP A B, Ob.tgt_snd A B⟩)⟩
  · rw [Ob.box, ← W.η.arr_inlT, ← W.η.arr_inrT]
    exact sup_le (aux ha k (by exact Arr.on_iff.mpr ⟨Ob.src_inl A B, Ob.tgt_inlP A B⟩)) (aux hb k (by exact Arr.on_iff.mpr ⟨Ob.src_inr A B, Ob.tgt_inrP A B⟩))
variable (W)

theorem hi_plus (ha : W.Bundle A) (hb : W.Bundle B) (t) :
    W.hi ((Sheet.HasPlus.plus A B)) t = (W.η.ob A).box (W.η.ob B) (W.hi A t) (W.hi B t) :=
  plus_cut (fun A => W.hi A t) (fun h => h.hi_le_full t) (fun i => i.map_hi t) ha hb

theorem lo_plus (ha : W.Bundle A) (hb : W.Bundle B) (t) :
    W.lo ((Sheet.HasPlus.plus A B)) t = (W.η.ob A).box (W.η.ob B) (W.lo A t) (W.lo B t) :=
  plus_cut (fun A => W.lo A t) (fun h => h.lo_le_full t) (fun i => i.map_lo t) ha hb

theorem slope_plus (ha : W.Bundle A) (hb : W.Bundle B) :
    W.slope ((Sheet.HasPlus.plus A B)) = W.slope A + W.slope B := by
  have h (t) : (W.slope ((Sheet.HasPlus.plus A B))).μ.real (Set.Ici t) =
      (W.slope A + W.slope B).μ.real (Set.Ici t) := by
    rw [(ha.plus hb).slope_Ici, W.hi_plus ha hb, SLaw.μ_add, MeasureTheory.measureReal_add_apply,
      ha.slope_Ici, hb.slope_Ici]
    exact Ob.len_box _ _ _ _ (ha.hi_le_full t) (hb.hi_le_full t)
  exact SLaw.TailLE.antisymm (fun t => (h t).le) (fun t => (h t).ge)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.Segment.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Set Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L : Type*} [ValLat L] {a b : L}
namespace Deg.Segment

scoped instance (priority := low) : ValLat (Icc a b) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := by
    rw [sub_add_sub_comm]
    change len (x.val ⊓ y.val) + len (x.val ⊔ y.val) - _ = _
    rw [len_val, ← sub_add_sub_comm]

lemma len_icc (x : Icc a b) : len x = len x.val - len a := rfl

scoped instance (priority := low) [Fact (a ≤ b)] : LenZero (Icc a b) :=
  ⟨sub_self _⟩

lemma gap_icc (x y : Icc a b) : gap x y = gap x.val y.val :=
  sub_sub_sub_cancel_right ..

scoped instance (priority := low) [PseudoMetricSpace L] [DistRank L] :
    DistRank (Icc a b) where
  eq x y := by rw [Subtype.dist_eq, DistRank.eq, d1, d1, gap_icc, gap_icc]
end Deg.Segment
namespace Deg
open scoped Segment
section
variable (D : Deg L ℝ) (a b : L)

abbrev seg : SLaw := (D.interval a b).slope

abbrev onSeg := D.restrict (· ∈ Icc a b)

lemma score_interval (t : ℝ) (x : Icc a b) :
    (D.interval a b).score t x = D.score t x - D.score t a := by
  simp only [score, deg_interval, Segment.len_icc]
  ring
end

structure Segment [OrderBot L] [TopologicalSpace L] (D : Deg L ℝ) (a b : L) : Prop where
  good : D.Good
  left : D.Reg a
  right : D.Reg b
  le : a ≤ b
variable [OrderBot L]
variable {D : Deg L ℝ} {c x u : L} {s t : ℝ}
section
variable [TopologicalSpace L]

lemma Good.segment (h : D.Good) (ha : D.Reg a) (hb : D.Reg b) (le : a ≤ b) :
    D.Segment a b := ⟨h, ha, hb, le⟩

lemma Good.left (h : D.Good) (ha : D.Reg a) : D.Segment ⊥ a := h.segment h.bot ha bot_le

lemma FullOn.right (h : D.FullOn u) (ha : D.Reg a) : D.Segment a u :=
  h.segment ha h.top (h.le ha)

lemma FullOn.whole (h : D.FullOn u) : D.Segment ⊥ u := h.left h.top

lemma FullOn.onSeg (h : D.FullOn u) : (D.onSeg ⊥ u).Same D where
  iff _ := ⟨And.left, fun hx => ⟨hx, bot_le, h.le hx⟩⟩
  eq _ := rfl
namespace Segment
variable (h : D.Segment a b)
include h

lemma trans (k : D.Segment b c) : D.Segment a c :=
  h.good.segment h.left k.right (h.le.trans k.le)

lemma pre (hx : (D.onSeg a b).Reg x) : D.Segment a x :=
  h.good.segment h.left hx.1 hx.2.1

lemma post (hx : (D.onSeg a b).Reg x) : D.Segment x b :=
  h.good.segment hx.1 h.right hx.2.2

lemma fact : Fact (a ≤ b) := ⟨h.le⟩

lemma full [Fact (a ≤ b)] : (D.interval a b).Full :=
  h.good.full_interval h.left h.right

lemma left' : (D.onSeg a b).Reg a := ⟨h.left, le_rfl, h.le⟩

lemma right' : (D.onSeg a b).Reg b := ⟨h.right, h.le, le_rfl⟩

lemma sortable : (D.onSeg a b).Sortable :=
  h.good.sortable.restrict_Icc ⟨_, h.left'⟩

lemma feasible : (D.onSeg a b).Feasible := h.sortable.toFeasible

lemma closedLaw [OrderClosedTopology L] : (D.onSeg a b).ClosedLaw :=
  h.good.closedLaw.restrict_Icc ⟨_, h.left'⟩
variable [LenZero L]

lemma score_le (hx : (D.onSeg a b).Reg x) (t) :
    D.score t x ≤ (D.onSeg a b).H t := h.feasible.score_le_H t hx

lemma H_le_iff {z} : (D.onSeg a b).H t ≤ z ↔
    ∀ x, (D.onSeg a b).Reg x → D.score t x ≤ z := h.feasible.H_le_iff

lemma H_interval (t) :
    (D.interval a b).H t = (D.onSeg a b).H t - D.score t a := by
  have := h.fact
  apply le_antisymm
  · rw [h.full.H_le_iff]
    intro x hx
    rw [score_interval]
    exact sub_le_sub (h.score_le ⟨hx, x.prop⟩ t) le_rfl
  · rw [sub_le_iff_le_add, h.H_le_iff]
    intro x hx
    rw [← sub_le_iff_le_add, ← score_interval D a b t ⟨x,hx.2⟩]
    exact h.full.score_le_H t hx.1

lemma opt_interval (x : Icc a b) :
    (D.interval a b).Opt t x ↔ (D.onSeg a b).Opt t x := by
  rw [Opt, Opt, reg_interval, h.H_interval, score_interval, sub_left_inj]
  simp only [onSeg, reg_restrict, x.prop, and_true]
  rfl

lemma opt_of_subset {a' b' : L} (k : D.Segment a' b') (l : a' ≤ a) (r : b ≤ b')
    (o : (D.onSeg a' b').Opt t x) (hx : x ∈ Icc a b) : (D.onSeg a b).Opt t x := by
  rw [h.feasible.opt_iff]
  rw [k.feasible.opt_iff] at o
  exact ⟨⟨o.1.1, hx⟩, fun y hy => o.2 y ⟨hy.1, l.trans hy.2.1, hy.2.2.trans r⟩⟩

lemma opt (o : D.Opt t x) (hx : x ∈ Icc a b) : (D.onSeg a b).Opt t x := by
  rw [h.feasible.opt_iff]
  rw [h.good.opt_iff] at o
  exact ⟨⟨o.1, hx⟩, fun y hy => o.2 y hy.1⟩
variable (k : D.Segment b c)
include k

lemma H_le (t) :
    (D.onSeg a c).H t ≤ (D.onSeg a b).H t + (D.onSeg b c).H t - D.score t b := by
  rw [(h.trans k).H_le_iff]
  rintro x ⟨hx, l, r⟩
  rw [le_sub_iff_add_le]
  have w := h.good.score_supermod hx h.right t
  rw [add_comm _ (D.score t (x ⊓ b))] at w
  exact w.trans
    (add_le_add
      (h.score_le ⟨h.good.inf hx h.right, le_inf l h.le, inf_le_right⟩ _)
      (k.score_le ⟨h.good.sup hx h.right, le_sup_right, sup_le r k.le⟩ _))

lemma H_mono_left (t) : (D.onSeg a b).H t ≤ (D.onSeg a c).H t := by
  rw [h.H_le_iff]
  rintro x ⟨hx, l, r⟩
  exact (h.trans k).score_le ⟨hx, l, r.trans k.le⟩ _

lemma H_mono_right (t) : (D.onSeg b c).H t ≤ (D.onSeg a c).H t := by
  rw [k.H_le_iff]
  rintro x ⟨hx, l, r⟩
  exact (h.trans k).score_le ⟨hx, h.le.trans l, r⟩ _

lemma opt_split : (D.onSeg a c).Opt t b ↔
    (D.onSeg a b).Opt t b ∧ (D.onSeg b c).Opt t b := by
  refine ⟨fun o => ⟨h.opt_of_subset (h.trans k) le_rfl k.le o h.right'.2,
    k.opt_of_subset (h.trans k) h.le le_rfl o k.left'.2⟩, ?_⟩
  rintro ⟨⟨-,hl⟩,⟨-,hr⟩⟩
  change D.score _ _ = _ at hl hr
  have x : (D.onSeg a c).Reg b := ⟨h.right, h.le, k.le⟩
  refine ⟨x, ((h.trans k).score_le x t).antisymm ((h.H_le k t).trans ?_)⟩
  rw [← hl, ← hr, add_sub_cancel_right]
end Segment

lemma FullOn.seg [LenZero L] (h : D.FullOn u) : D.seg ⊥ u = D.slope :=
  slope_congr fun t => by
    rw [h.whole.H_interval, h.onSeg.H]
    simp [score, h.deg_bot, LenZero.len_bot]
end
variable [LenZero L] [PseudoMetricSpace L] [DistRank L]
namespace Segment
variable (h : D.Segment a b)
include h

omit [LenZero L] in
lemma mass : (D.seg a b).mass = len b - len a :=
  have := h.fact
  h.full.mass

omit [LenZero L] in
lemma moment : (D.seg a b).moment = D.deg b - D.deg a :=
  have := h.fact
  h.full.moment

lemma call (t) : (D.seg a b).call t = (D.onSeg a b).H t - D.score t a := by
  have := h.fact
  rw [seg, h.full.call, h.H_interval]

lemma put (t) : (D.seg a b).put t = (D.onSeg a b).H t - D.score t b := by
  have := h.fact
  rw [seg, h.full.put, h.H_interval, score_interval, sub_sub_sub_cancel_right]
  rfl

lemma upper : (D.seg a b).Upper t ↔ (D.onSeg a b).Opt t a := by
  rw [SLaw.upper_iff, h.call, sub_eq_zero, eq_comm, Opt, and_iff_right h.left']
  rfl

lemma lower : (D.seg a b).Lower t ↔ (D.onSeg a b).Opt t b := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, eq_comm, Opt, and_iff_right h.right']
  rfl

lemma upper_iff : (D.seg a b).Upper t ↔
    ∀ x, D.Reg x → x ∈ Icc a b → D.score t x ≤ D.score t a := by
  rw [h.upper, h.feasible.opt_iff, and_iff_right h.left']
  simp only [onSeg, reg_restrict, and_imp]
  rfl

lemma lower_iff : (D.seg a b).Lower t ↔
    ∀ x, D.Reg x → x ∈ Icc a b → D.score t x ≤ D.score t b := by
  rw [h.lower, h.feasible.opt_iff, and_iff_right h.right']
  simp only [onSeg, reg_restrict, and_imp]
  rfl

lemma lower_of_opt (o : D.Opt t b) : (D.seg a b).Lower t :=
  h.lower.mpr (h.opt o h.right'.2)

lemma upper_of_opt (o : D.Opt t a) : (D.seg a b).Upper t :=
  h.upper.mpr (h.opt o h.left'.2)
variable (k : D.Segment b c)
include k

lemma call_subadd (t) :
    (D.seg a c).call t ≤ (D.seg a b).call t + (D.seg b c).call t := by
  rw [(h.trans k).call, h.call, k.call]
  linarith [h.H_le k t]

lemma put_subadd (t) :
    (D.seg a c).put t ≤ (D.seg a b).put t + (D.seg b c).put t := by
  rw [(h.trans k).put, h.put, k.put]
  linarith [h.H_le k t]

lemma call_mono (t) : (D.seg a b).call t ≤ (D.seg a c).call t := by
  rw [h.call, (h.trans k).call]
  exact sub_le_sub (h.H_mono_left k t) le_rfl

lemma put_mono (t) : (D.seg b c).put t ≤ (D.seg a c).put t := by
  rw [k.put, (h.trans k).put]
  exact sub_le_sub (h.H_mono_right k t) le_rfl

lemma opt_iff : (D.onSeg a c).Opt t b ↔
    (D.seg a b).Lower t ∧ (D.seg b c).Upper t := by
  rw [h.opt_split k, h.lower, k.upper]

lemma H_add (o : (D.onSeg a c).Opt s b) (t) :
    (D.onSeg a c).H t = (D.onSeg a b).H t + (D.onSeg b c).H t - D.score t b := by
  apply (h.H_le k t).antisymm
  obtain ⟨l,r⟩ := (h.opt_iff k).mp o
  rcases le_total s t with st|ts
  · have z := (r.mono st).call
    rw [k.call] at z
    linarith [h.H_mono_left k t]
  · have z := (l.mono ts).put
    rw [h.put] at z
    linarith [h.H_mono_right k t]

lemma add (o : (D.onSeg a c).Opt t b) :
    D.seg a c = D.seg a b + D.seg b c := by
  refine SLaw.call_ext fun s => ?_
  rw [SLaw.call_add, (h.trans k).call, h.H_add k o, h.call, k.call]
  ring

lemma add_of_opt (o : D.Opt t b) : D.seg a c = D.seg a b + D.seg b c :=
  h.add k ((h.trans k).opt o ⟨h.le,k.le⟩)
end Segment

omit [LenZero L] in
lemma Good.seg_self (h : D.Good) (ha : D.Reg a) : D.seg a a = 0 := by
  rw [← SLaw.mass_eq_zero, (h.segment ha ha le_rfl).mass, sub_self]

lemma FullOn.split_iff (h : D.FullOn u) (hx : D.Reg x) :
    D.Opt t x ↔ (D.seg ⊥ x).Lower t ∧ (D.seg x u).Upper t := by
  rw [← (h.left hx).opt_iff (h.right hx), h.onSeg.opt]

lemma FullOn.split (h : D.FullOn u) (hx : D.Opt t x) :
    D.slope = D.seg ⊥ x + D.seg x u :=
  h.seg.symm.trans ((h.left hx.1).add_of_opt (h.right hx.1) hx)
end Deg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Cat.Slice.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

structure Slice (C : Sheet) where
  host : C.Ob
  mid : C.Ob
  obj : C.Ob
  i : C.Arr
  p : C.Arr
variable {C : Sheet}
namespace Slice

structure Valid (s : C.Slice) : Prop where
  i : (Sheet.Arr.On s.i s.mid s.host)
  p : (Sheet.Arr.On s.p s.mid s.obj)
  mono : s.i.Mono
  epi : s.p.Epi

def pull (s : C.Slice) (V : C.Cut) : C.Cut := s.i.map (s.p.comap V)

def push (s : C.Slice) (U : C.Cut) : C.Cut := s.p.map (s.i.comap U)

def lo (s : C.Slice) : C.Cut := s.pull ⊥

def hi (s : C.Slice) : C.Cut := s.i.im

def Rel (s : C.Slice) (x y : C.El) : Prop :=
  ∃ z ∈ s.mid.full, s.i z = x ∧ s.p z = y

structure Span (s t : C.Slice) (f : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : (Sheet.Arr.On f s.host t.host)
  lo : f.map s.lo ≤ t.lo
  hi : f.map s.hi ≤ t.hi

structure Over (s t : C.Slice) (f g : C.Arr) : Prop where
  src : s.Valid
  tgt : t.Valid
  arr : (Sheet.Arr.On f s.host t.host)
  obj : (Sheet.Arr.On g s.obj t.obj)
  sq : ∃ h : C.Arr, ((Sheet.Arr.On h s.mid t.mid)) ∧
    (Sheet.Arr.comp f s.i) = (Sheet.Arr.comp t.i h) ∧ (Sheet.Arr.comp g s.p) = (Sheet.Arr.comp t.p h)
def actChoice (s t : C.Slice) (f : C.Arr) : {g // (∃ g, Over s t f g) → Over s t f g} := by
  classical
  exact if h : ∃ g, Over s t f g then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s.obj.zero t.obj, fun hyp => (h hyp).elim⟩

def act (s t : C.Slice) (f : C.Arr) : C.Arr := (actChoice s t f).1

structure Same (s t : C.Slice) : Prop where
  src : s.Valid
  tgt : t.Valid
  host : s.host = t.host
  obj : s.obj = t.obj
  rel : s.Rel = t.Rel

structure Flatten (s t u : C.Slice) : Prop where
  fst : s.Valid
  snd : t.Valid
  tot : u.Valid
  host : u.host = s.host
  mid : s.obj = t.host
  obj : u.obj = t.obj
  rel (x z) : u.Rel x z ↔ ∃ y, s.Rel x y ∧ t.Rel y z
def compositeChoice (s t : C.Slice) : {u // (∃ u, Flatten s t u) → Flatten s t u} := by
  classical
  exact if h : ∃ u, Flatten s t u then ⟨h.choose, fun _ => h.choose_spec⟩
    else ⟨s, fun hyp => (h hyp).elim⟩

def compositeCore (s t : C.Slice) : C.Slice := (compositeChoice s t).1

def thenDo (s t : C.Slice) : C.Slice :=
  { compositeCore s t with host := s.host, obj := t.obj }

theorem flatten_thenDo_of_exists {s t : C.Slice} (h : ∃ u, Flatten s t u) :
    Flatten s t (s.thenDo t) := by
  have hc : Flatten s t (compositeCore s t) := by
    exact (compositeChoice s t).2 h
  have e : s.thenDo t = compositeCore s t := by
    unfold thenDo
    generalize compositeCore s t = c at *
    rw [←hc.host, ←hc.obj]
  exact e.symm ▸ hc

instance : HasPlus C.Slice where
  plus s t := ⟨(Sheet.HasPlus.plus s.host t.host), (Sheet.HasPlus.plus s.mid t.mid), (Sheet.HasPlus.plus s.obj t.obj), (Sheet.HasPlus.plus s.i t.i), (Sheet.HasPlus.plus s.p t.p)⟩
end Slice

def Ob.whole (X : C.Ob) : C.Slice := ⟨X, X, X, X.id, X.id⟩

def Ob.slice [C.Ab] (X : C.Ob) (lo hi : C.Cut) : C.Slice :=
  ⟨X, X.sub hi, X.cell lo hi, X.incl hi, X.cls lo hi⟩

def Ob.subSlice [C.Reg] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X.sub U, X.sub U, X.incl U, (X.sub U).id⟩

def Ob.quotSlice [C.Coker] (X : C.Ob) (U : C.Cut) : C.Slice :=
  ⟨X, X, X.quot U, X.id, X.proj U⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Slice.MapDefs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} (F : C.Map D)

def slice (s : C.Slice) : D.Slice :=
  ⟨F.ob s.host, F.ob s.mid, F.ob s.obj, F.arr s.i, F.arr s.p⟩

structure SliceDom (s : C.Slice) : Prop where
  host : F.Dom s.host
  mid : F.Dom s.mid
  obj : F.Dom s.obj

@[simp] theorem host_slice (s : C.Slice) :
    (F.slice s).host = F.ob s.host := rfl

@[simp] theorem mid_slice (s : C.Slice) :
    (F.slice s).mid = F.ob s.mid := rfl

@[simp] theorem obj_slice (s : C.Slice) :
    (F.slice s).obj = F.ob s.obj := rfl

@[simp] theorem i_slice (s : C.Slice) :
    (F.slice s).i = F.arr s.i := rfl

@[simp] theorem p_slice (s : C.Slice) :
    (F.slice s).p = F.arr s.p := rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- C03.Slice.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable (W : Coh)

structure Sat (s : W.C.Slice) : Prop where
  valid : s.Valid
  host : W.Bundle s.host
  obj : W.Bundle s.obj
  hi : W.Saturated s.host s.hi

def slice (A : W.C.Ob) (lo hi : W.G.Cut) : W.C.Slice :=
  A.slice (W.sat A lo) (W.sat A hi)

def cell (A : W.C.Ob) (lo hi : W.G.Cut) : W.C.Ob := (W.slice A lo hi).obj

def preSlice (A : W.C.Ob) (x : W.G.Cut) : W.C.Slice :=
  A.subSlice (W.sat A x)

def postSlice (A : W.C.Ob) (x : W.G.Cut) : W.C.Slice :=
  A.quotSlice (W.sat A x)
variable (A : W.C.Ob)

@[simp] theorem host_slice (x y : W.G.Cut) :
    (W.slice A x y).host = A := rfl

@[simp] theorem mid_slice (x y : W.G.Cut) :
    (W.slice A x y).mid = W.pre A y := rfl

@[simp] theorem obj_slice (x y : W.G.Cut) :
    (W.slice A x y).obj = W.cell A x y := rfl

@[simp] theorem i_slice (x y : W.G.Cut) :
    (W.slice A x y).i = W.inc A y := rfl

@[simp] theorem host_preSlice (x : W.G.Cut) :
    (W.preSlice A x).host = A := rfl

@[simp] theorem mid_preSlice (x : W.G.Cut) :
    (W.preSlice A x).mid = W.pre A x := rfl

@[simp] theorem obj_preSlice (x : W.G.Cut) :
    (W.preSlice A x).obj = W.pre A x := rfl

@[simp] theorem i_preSlice (x : W.G.Cut) :
    (W.preSlice A x).i = W.inc A x := rfl

@[simp] theorem p_preSlice (x : W.G.Cut) :
    (W.preSlice A x).p = (W.pre A x).id := rfl

@[simp] theorem host_postSlice (x : W.G.Cut) :
    (W.postSlice A x).host = A := rfl

@[simp] theorem mid_postSlice (x : W.G.Cut) :
    (W.postSlice A x).mid = A := rfl

@[simp] theorem obj_postSlice (x : W.G.Cut) :
    (W.postSlice A x).obj = W.post A x := rfl

@[simp] theorem i_postSlice (x : W.G.Cut) :
    (W.postSlice A x).i = A.id := rfl

@[simp] theorem p_postSlice (x : W.G.Cut) :
    (W.postSlice A x).p = W.proj A x := rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Coh.Interval.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
open Conjectures.Bsd.SeedC03.Coh.Bundle
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

@[simp] theorem src_inc (A X) : (W.inc A X).src = W.pre A X :=
  A.src_incl _

@[simp] theorem tgt_inc (A X) : (W.inc A X).tgt = A :=
  A.tgt_incl _

@[simp] theorem src_proj (A X) : (W.proj A X).src = A :=
  A.src_proj _

@[simp] theorem tgt_proj (A X) : (W.proj A X).tgt = W.post A X :=
  A.tgt_proj _

theorem inc_on (A X) : (Sheet.Arr.On (W.inc A X) (W.pre A X) A) := by exact Arr.on_iff.mpr ⟨src_inc W A X, tgt_inc W A X⟩

theorem proj_on (A X) : (Sheet.Arr.On (W.proj A X) A (W.post A X)) := by exact Arr.on_iff.mpr ⟨src_proj W A X, tgt_proj W A X⟩

theorem shortExact (A X) : ShortExact (W.inc A X) (W.proj A X) :=
  A.shortExact _

@[simp] theorem mono_inc (A X) : (W.inc A X).Mono :=
  A.mono_incl _

@[simp] theorem epi_proj (A X) : (W.proj A X).Epi :=
  A.epi_proj _

theorem Bundle.pre {W : Coh} {A} (h : W.Bundle A) (X) :
    W.Bundle (W.pre A X) := h.sub _
namespace Reg
variable {W} (h : W.Reg A X)
include h

theorem im_inc : (W.inc A X).im = W.sat A X :=
  Ob.im_incl h.sat_le

theorem ker_proj : (W.proj A X).ker = W.sat A X :=
  Ob.ker_proj h.sat_le

theorem saturated_inc : W.Saturated A (W.inc A X).im := by
  rw [h.im_inc]; exact h.saturated

theorem bundle_pre : W.Bundle (W.pre A X) :=
  h.bundle.pre X

theorem bundle_post : W.Bundle (W.post A X) :=
  h.saturated.bundle

theorem d_pre : W.d (W.pre A X) = W.deg A X :=
  W.d_sub h.sat_le

theorem d_post : W.d (W.post A X) = W.d A - W.deg A X :=
  W.d_quot h.sat_le

theorem r_pre : W.r (W.pre A X) = len X := by
  rw [Coh.pre, W.r_sub h.sat_le, h.eta_sat]

theorem r_post : W.r (W.post A X) = W.r A - len X := by
  rw [post, W.r_quot h.sat_le, h.eta_sat]
variable [W.Strict]

theorem eta_pre :
    W.η.ob (W.pre A X) = (W.η.ob A).sub X := by
  rw [Coh.pre, W.η.ob_subT h.sat_le, h.eta_sat]

theorem eta_post :
    W.η.ob (W.post A X) = (W.η.ob A).quot X := by
  rw [post, W.η.ob_quotT h.sat_le, h.eta_sat]

theorem eta_inc :
    W.η.arr (W.inc A X) = (W.η.ob A).incl X := by
  rw [inc, W.η.arr_inclT h.sat_le, h.eta_sat]

theorem eta_proj :
    W.η.arr (W.proj A X) = (W.η.ob A).proj X := by
  rw [proj, W.η.arr_projT h.sat_le, h.eta_sat]

theorem reg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.Reg A (((W.η.ob A).incl X).map Y) := by
  rw [← h.eta_inc]
  exact k.map h.bundle (W.inc_on A X)

theorem reg_incl_comap (k : W.Reg A Y) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) := by
  rw [← h.eta_inc]
  exact k.comap h.bundle_pre (W.inc_on A X)

theorem sat_incl_map (k : W.Reg (W.pre A X) Y) :
    W.sat A (((W.η.ob A).incl X).map Y) = (W.inc A X).map (W.sat (W.pre A X) Y) := by
  rw [← h.eta_inc]
  exact k.sat_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem sat_incl_comap (k : W.Reg A Y) :
    W.sat (W.pre A X) (((W.η.ob A).incl X).comap Y) = (W.inc A X).comap (W.sat A Y) := by
  rw [← h.eta_inc]
  exact k.sat_comap (W.inc_on A X)

theorem deg_incl_map (k : W.Reg (W.pre A X) Y) :
    W.deg A (((W.η.ob A).incl X).map Y) = W.deg (W.pre A X) Y := by
  rw [← h.eta_inc]
  exact k.deg_map_of_mono (W.inc_on A X) (W.mono_inc ..) h.saturated_inc

theorem deg_incl_comap_inf (k : W.Reg A Y) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A (X ⊓ Y) := by
  rw [← h.deg_incl_map (h.reg_incl_comap k), Arr.map_comap, Ob.im_incl h.le]

theorem deg_incl_comap (k : W.Reg A Y) (l : Y ≤ X) :
    W.deg (W.pre A X) (((W.η.ob A).incl X).comap Y) = W.deg A Y := by
  rw [h.deg_incl_comap_inf k, inf_eq_right.mpr l]

theorem le_pre (k : W.Reg (W.pre A X) Y) : Y ≤ ((W.η.ob A).sub X).full := by
  rw [← h.eta_pre]
  exact k.le

theorem reg_incl_map_iff (y : Y ≤ ((W.η.ob A).sub X).full) :
    W.Reg A (((W.η.ob A).incl X).map Y) ↔ W.Reg (W.pre A X) Y := by
  refine ⟨fun k => ?_, h.reg_incl_map⟩
  have := h.reg_incl_comap k
  rwa [((W.η.ob A).mono_incl X).comap_map (by exact le_trans y (Eq.mpr (congrArg (fun x => ((W.η.ob A).sub X).full ≤ x.full) (Ob.src_incl (W.η.ob A) X)) (le_refl ((W.η.ob A).sub X).full)))] at this

theorem reg_incl_comap_iff (l : Y ≤ X) :
    W.Reg (W.pre A X) (((W.η.ob A).incl X).comap Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_incl_comap⟩
  have := h.reg_incl_map k
  rwa [Arr.map_comap, Ob.im_incl h.le, inf_eq_right.mpr l] at this

theorem reg_proj_map (k : W.Reg A Y) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) := by
  rw [← h.eta_proj]
  exact k.map h.bundle_post (W.proj_on A X)

theorem reg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.Reg A (((W.η.ob A).proj X).comap Y) := by
  rw [← h.eta_proj]
  exact k.comap h.bundle (W.proj_on A X)

theorem sat_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.sat (W.post A X) (((W.η.ob A).proj X).map Y) = (W.proj A X).map (W.sat A Y) := by
  rw [← h.eta_proj]
  apply k.sat_map_of_epi (W.proj_on A X) (W.epi_proj ..)
  rwa [h.eta_proj, Ob.ker_proj h.le]

theorem sat_proj_comap (k : W.Reg (W.post A X) Y) :
    W.sat A (((W.η.ob A).proj X).comap Y) = (W.proj A X).comap (W.sat (W.post A X) Y) := by
  rw [← h.eta_proj]
  exact k.sat_comap (W.proj_on A X)

theorem deg_proj_comap (k : W.Reg (W.post A X) Y) :
    W.deg A (((W.η.ob A).proj X).comap Y) = W.deg A X + W.deg (W.post A X) Y := by
  rw [← h.eta_proj, k.deg_comap_of_epi (W.proj_on A X) (W.epi_proj ..),
    h.ker_proj, W.charge_sat, add_comm]

theorem deg_proj_map_sup (k : W.Reg A Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A (X ⊔ Y) - W.deg A X := by
  rw [eq_sub_iff_add_eq, add_comm, ← h.deg_proj_comap (h.reg_proj_map k), Arr.comap_map,
    Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr k.le]

theorem deg_proj_map (k : W.Reg A Y) (l : X ≤ Y) :
    W.deg (W.post A X) (((W.η.ob A).proj X).map Y) = W.deg A Y - W.deg A X := by
  rw [h.deg_proj_map_sup k, sup_eq_right.mpr l]

theorem le_post (k : W.Reg (W.post A X) Y) : Y ≤ ((W.η.ob A).quot X).full := by
  rw [← h.eta_post]
  exact k.le

theorem reg_proj_comap_iff (y : Y ≤ ((W.η.ob A).quot X).full) :
    W.Reg A (((W.η.ob A).proj X).comap Y) ↔ W.Reg (W.post A X) Y := by
  refine ⟨fun k => ?_, h.reg_proj_comap⟩
  have := h.reg_proj_map k
  rwa [((W.η.ob A).epi_proj X).map_comap (by exact le_trans y (Eq.mpr (congrArg (fun x => ((W.η.ob A).quot X).full ≤ x.full) (Ob.tgt_proj (W.η.ob A) X)) (le_refl ((W.η.ob A).quot X).full)))] at this

theorem reg_proj_map_iff (l : X ≤ Y) (y : Y ≤ (W.η.ob A).full) :
    W.Reg (W.post A X) (((W.η.ob A).proj X).map Y) ↔ W.Reg A Y := by
  refine ⟨fun k => ?_, h.reg_proj_map⟩
  have := h.reg_proj_comap k
  rwa [Arr.comap_map, Ob.ker_proj h.le, Ob.src_proj, inf_eq_left.mpr y,
    sup_eq_right.mpr l] at this
end Reg
section
variable [W.Strict]

theorem pre_full (A) : W.pre A (W.η.ob A).full = A := by
  rw [Coh.pre, sat_full, Ob.sub_full]

theorem post_full (A) : W.post A (W.η.ob A).full = 0 := by
  rw [post, sat_full, Ob.quot_full]

theorem inc_full (A) : W.inc A (W.η.ob A).full = A.id := by
  rw [inc, sat_full, Ob.incl_full]

theorem proj_full (A) : W.proj A (W.η.ob A).full = A.zero 0 := by
  rw [proj, sat_full, Ob.proj_full]
namespace Bundle
variable {W}

theorem pre_bot (a : W.Bundle A) : W.pre A ⊥ = 0 := by
  rw [Coh.pre, a.sat_bot, Ob.sub_bot]

theorem post_bot (a : W.Bundle A) : W.post A ⊥ = A := by
  rw [post, a.sat_bot, Ob.quot_bot]

theorem inc_bot (a : W.Bundle A) : W.inc A ⊥ = (0 : W.C.Ob).zero A := by
  rw [inc, a.sat_bot, Ob.incl_bot]

theorem proj_bot (a : W.Bundle A) : W.proj A ⊥ = A.id := by
  rw [proj, a.sat_bot, Ob.proj_bot]
end Bundle
end

noncomputable def preMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.subMap (W.sat f.src X) (W.sat f.tgt Y)

noncomputable def postMap (f : W.C.Arr) (X Y : W.G.Cut) : W.C.Arr :=
  f.quotMap (W.sat f.src X) (W.sat f.tgt Y)

@[simp] theorem src_preMap (f X Y) : (W.preMap f X Y).src = W.pre f.src X :=
  f.src_subMap ..

@[simp] theorem tgt_preMap (f X Y) : (W.preMap f X Y).tgt = W.pre f.tgt Y :=
  f.tgt_subMap ..

@[simp] theorem src_postMap (f X Y) : (W.postMap f X Y).src = W.post f.src X :=
  f.src_quotMap ..

@[simp] theorem tgt_postMap (f X Y) : (W.postMap f X Y).tgt = W.post f.tgt Y :=
  f.tgt_quotMap ..

theorem preMap_on (hf : (Sheet.Arr.On f A B)) (X Y) : (Sheet.Arr.On (W.preMap f X Y) (W.pre A X) (W.pre B Y)) :=
  by exact Arr.on_iff.mpr ⟨Eq.trans (src_preMap W f X Y) (congrArg (fun x => W.pre x X) (Arr.on_iff.mp hf).left), Eq.trans (tgt_preMap W f X Y) (congrArg (fun x => W.pre x Y) (Arr.on_iff.mp hf).right)⟩

theorem postMap_on (hf : (Sheet.Arr.On f A B)) (X Y) : (Sheet.Arr.On (W.postMap f X Y) (W.post A X) (W.post B Y)) :=
  by exact Arr.on_iff.mpr ⟨Eq.trans (src_postMap W f X Y) (congrArg (fun x => W.post x X) (Arr.on_iff.mp hf).left), Eq.trans (tgt_postMap W f X Y) (congrArg (fun x => W.post x Y) (Arr.on_iff.mp hf).right)⟩
section
variable (hf : (Sheet.Arr.On f A B)) (h : W.Reg A X) (k : W.Reg B Y)
variable (l : (W.η.arr f).map X ≤ Y)
include hf h k l

theorem inc_preMap : (Sheet.Arr.comp (W.inc B Y) (W.preMap f X Y)) = (Sheet.Arr.comp f (W.inc A X)) := by
  rw [preMap, hf.src, hf.tgt]
  exact hf.incl_subMap (h.map_sat_le k hf l)

theorem postMap_proj : (Sheet.Arr.comp (W.postMap f X Y) (W.proj A X)) = (Sheet.Arr.comp (W.proj B Y) f) := by
  rw [postMap, hf.src, hf.tgt]
  exact hf.quotMap_proj (h.map_sat_le k hf l)

theorem mono_preMap (m : f.Mono) : (W.preMap f X Y).Mono := by
  rw [preMap, hf.src, hf.tgt]
  exact m.subMap (h.map_sat_le k hf l)

theorem epi_postMap (e : f.Epi) : (W.postMap f X Y).Epi := by
  rw [postMap, hf.src, hf.tgt]
  exact e.quotMap (h.map_sat_le k hf l)

theorem eta_preMap [W.Strict] : W.η.arr (W.preMap f X Y) = (W.η.arr f).subMap X Y := by
  (focus (rewrite [preMap, hf.src, hf.tgt, W.η.arr_subMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hf).right) (le_refl B.full)); try with_reducible rfl))

theorem eta_postMap [W.Strict] : W.η.arr (W.postMap f X Y) = (W.η.arr f).quotMap X Y := by
  (focus (rewrite [postMap, hf.src, hf.tgt, W.η.arr_quotMapT (h.map_sat_le k hf l), h.eta_sat, k.eta_sat]; rotate_left; exact le_trans (Reg.sat_le h) (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (Arr.on_iff.mp hf).left) (le_refl A.full)); exact le_trans (Reg.sat_le k) (Eq.mpr (congrArg (fun x => B.full ≤ x.full) (Arr.on_iff.mp hf).right) (le_refl B.full)); try with_reducible rfl))
end

theorem preMap_id (A : W.C.Ob) (X) : W.preMap A.id X X = (W.pre A X).id :=
  Arr.subMap_id ..

theorem postMap_id (A : W.C.Ob) (X) : W.postMap A.id X X = (W.post A X).id :=
  Arr.quotMap_id ..
section
variable {D : W.C.Ob} {Z : W.G.Cut}
variable (hf : (Sheet.Arr.On f A B)) (hg : (Sheet.Arr.On g B D))
variable (h : W.Reg A X) (k : W.Reg B Y) (t : W.Reg D Z)
variable (l : (W.η.arr f).map X ≤ Y) (m : (W.η.arr g).map Y ≤ Z)
include hf hg h k t l m

theorem preMap_comp :
    W.preMap ((Sheet.Arr.comp g f)) X Z = (Sheet.Arr.comp (W.preMap g Y Z) (W.preMap f X Y)) := by
  simp only [preMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.subMap_comp (by exact Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Arr.on_iff.mp hg).left)) (h.map_sat_le k hf l) (k.map_sat_le t hg m)

theorem postMap_comp :
    W.postMap ((Sheet.Arr.comp g f)) X Z = (Sheet.Arr.comp (W.postMap g Y Z) (W.postMap f X Y)) := by
  simp only [postMap, Arr.src_comp, Arr.tgt_comp, hf.src, hf.tgt, hg.src, hg.tgt]
  exact Arr.quotMap_comp (by exact Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Arr.on_iff.mp hg).left)) (h.map_sat_le k hf l) (k.map_sat_le t hg m)
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Pressure.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Pens
open Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Pens
variable {ι κ L M : Type*}
variable (p : Pens ι L)

instance [TopologicalSpace L] : TopologicalSpace (Pens ι L) :=
  TopologicalSpace.induced (fun p ↦ (p.w, p.tgt)) inferInstance
end Pens
namespace Deg
variable {L ι : Type*} (D : Deg L ℝ)
variable [Min L] [Len L]
section
variable [Fintype ι] (p : Pens ι L)
end
end Deg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Pressure.SlicedDefs.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Sheet
variable {C : Sheet} {V : Type*} [Sub V]

structure Sliced (D : Deg C.Cut V) (s : C.Slice) (E : Deg C.Cut V) : Prop where
  valid : s.Valid
  lo : D.Reg s.lo
  hi : D.Reg s.hi
  reg (x) : E.Reg x ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg {x} : E.Reg x → E.deg x = D.deg (s.pull x) - D.deg s.lo

noncomputable def slice (D : Deg C.Cut V) (s : C.Slice) : Deg C.Cut V where
  Reg x := x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg x := D.deg (s.pull x) - D.deg s.lo

lemma sliced_slice {D : Deg C.Cut V} {s : C.Slice} (hs : s.Valid)
    (hlo : D.Reg s.lo) (hhi : D.Reg s.hi) :
    D.Sliced s (D.slice s) :=
  ⟨hs, hlo, hhi, fun _ => .rfl, fun _ => rfl⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- Pressure.ScoreCover.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L M : Type*}
section
variable [Len L] [Len M]

structure ScoreCover (D : Deg L ℝ) (E : Deg M ℝ)
    (f : L → M) (t u a b : ℝ) : Prop where
  pos : 0 < a
  reg {x} : D.Reg x → E.Reg (f x)
  onto {y} : E.Reg y → ∃ x, D.Reg x ∧ f x = y
  score {x} : D.Reg x → E.score u (f x) = a * D.score t x + b
end
namespace ScoreCover
variable [ValLat L] [OrderBot L] [LenZero L]
variable {D : Deg L ℝ} {E : Deg M ℝ} {f : L → M}
variable {t u a b : ℝ}
section
variable [Len M] (h : D.ScoreCover E f t u a b) (hd : D.Feasible)
include h hd

lemma H : E.H u = a * D.H t + b := by
  apply IsLUB.csSup_eq
  · constructor
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h.onto hy
      rw [h.score hx]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hd.score_le_H t hx) h.pos.le) _
    · intro y hy
      rw [← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ h.pos]
      apply hd.H_le_iff.mpr
      intro x hx
      rw [le_div_iff₀ h.pos, le_sub_iff_add_le, mul_comm, ← h.score hx]
      exact hy ⟨_,h.reg hx,rfl⟩
  · obtain ⟨x,hx⟩ := hd.nonempty
    exact ⟨_,_,h.reg hx,rfl⟩

lemma opt_iff {x} (hx : D.Reg x) : D.Opt t x ↔ E.Opt u (f x) := by
  simp [Opt, hx, h.reg hx, h.score hx, h.H hd, h.pos.ne']

lemma opt {x} (hx : D.Opt t x) : E.Opt u (f x) := (h.opt_iff hd hx.1).mp hx

lemma onto_opt {y} (hy : E.Opt u y) : ∃ x, D.Opt t x ∧ f x = y := by
  obtain ⟨x,hx,rfl⟩ := h.onto hy.1
  exact ⟨_,(h.opt_iff hd hx).mpr hy,rfl⟩
end
end ScoreCover
variable [ValLat M] [Strict M] [Nonempty M]
variable {E : Deg M ℝ} {u : ℝ}

lemma hi_of_max {x} (hx : E.Opt u x) (hm : ∀ y, E.Opt u y → y ≤ x) :
    E.hi u = x := by
  have e : ∃ z, E.Opt u z ∧ ∀ y, E.Opt u y → len y ≤ len z :=
    ⟨_, hx, fun _ hy => len_mono (hm _ hy)⟩
  obtain ⟨h, h'⟩ := Classical.epsilon_spec e
  by_contra ne
  exact (Strict.strictMono_len (lt_of_le_of_ne (hm _ h) ne)).not_ge (h' _ hx)

lemma lo_of_min {x} (hx : E.Opt u x) (hm : ∀ y, E.Opt u y → x ≤ y) :
    E.lo u = x := by
  have e : ∃ z, E.Opt u z ∧ ∀ y, E.Opt u y → len z ≤ len y :=
    ⟨_, hx, fun _ hy => len_mono (hm _ hy)⟩
  obtain ⟨h, h'⟩ := Classical.epsilon_spec e
  by_contra ne
  exact (Strict.strictMono_len (lt_of_le_of_ne (hm _ h) (Ne.symm ne))).not_ge (h' _ hx)
namespace ScoreCover
variable [ValLat L] [OrderBot L] [LenZero L] [MetricSpace L] [DistRank L] [IicComplete L]
variable {D : Deg L ℝ} {f : L → M} {t a b : ℝ}
variable (h : D.ScoreCover E f t u a b) (hd : D.ClosedLaw)
include h hd

lemma hi (hf : MonotoneOn f {x | D.Reg x}) : E.hi u = f (D.hi t) := by
  apply hi_of_max (h.opt hd.toFeasible (hd.hi_opt t))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.onto_opt hd.toFeasible hy
  exact hf hx.1 (hd.hi_reg t) (hd.le_hi hx)

lemma lo (hf : MonotoneOn f {x | D.Reg x}) : E.lo u = f (D.lo t) := by
  apply lo_of_min (h.opt hd.toFeasible (hd.lo_opt t))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.onto_opt hd.toFeasible hy
  exact hf (hd.lo_reg t) hx.1 (hd.lo_le hx)
end ScoreCover
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- Pressure.Pens.lean
section
section
open Conjectures.Bsd.SeedC03.Pens
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Pens
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {ι κ L M N : Type*}
section Projections
variable (p : Pens ι L) (q : Pens κ L) (w : ℝ) (x : L) (f : L → M)

@[simp] theorem w_single : (single w x).w = (fun _ ↦ w) := rfl

@[simp] theorem tgt_single : (single w x).tgt = (fun _ ↦ x) := rfl

@[simp] theorem w_map : (p.map f).w = p.w := rfl

@[simp] theorem tgt_map : (p.map f).tgt = (fun i ↦ f (p.tgt i)) := rfl

@[simp] theorem w_scale : (p.scale w).w = (fun i ↦ w * p.w i) := rfl

@[simp] theorem tgt_scale : (p.scale w).tgt = p.tgt := rfl

@[simp] theorem w_append : (p.append q).w = Sum.elim p.w q.w := rfl

@[simp] theorem tgt_append : (p.append q).tgt = Sum.elim p.tgt q.tgt := rfl

@[simp] theorem w_push : (p.push w x).w = Sum.elim p.w (fun _ ↦ w) := rfl

@[simp] theorem tgt_push : (p.push w x).tgt = Sum.elim p.tgt (fun _ ↦ x) := rfl

@[simp] theorem w_reindex (r : κ → ι) : (p.reindex r).w = (fun i ↦ p.w (r i)) := rfl

@[simp] theorem tgt_reindex (r : κ → ι) : (p.reindex r).tgt = (fun i ↦ p.tgt (r i)) := rfl
end Projections
section Algebra
variable (p : Pens ι L) (q : Pens κ L) (w c : ℝ) (x : L) (f : L → M)

theorem ext {p q : Pens ι L} (hw : p.w = q.w) (ht : p.tgt = q.tgt) : p = q := by
  cases p
  cases q
  congr

alias contDOne := Conjectures.Bsd.SeedC03.HeckeWeil.AR.continuous_d1

theorem eq_empty (p : Pens Empty L) : p = empty := by apply Pens.ext <;> funext i <;> cases i

@[simp] theorem map_empty : map (ι := Empty) empty f = empty := eq_empty _

@[simp] theorem map_single : (single w x).map f = single w (f x) := rfl

@[simp] theorem map_append :
    (p.append q).map f = (p.map f).append (q.map f) := by
  apply Pens.ext <;> funext i <;> cases i <;> rfl

@[simp] theorem map_push :
    (p.push w x).map f = (p.map f).push w (f x) := map_append ..

theorem map_map (g : M → N) :
    (p.map f).map g = p.map (fun i ↦ g (f i)) := rfl

@[simp] theorem map_id : p.map (fun x ↦ x) = p := rfl

@[simp] theorem scale_empty : scale (L := L) empty c = empty := eq_empty _

@[simp] theorem scale_single : (single w x).scale c = single (c * w) x := rfl

@[simp] theorem scale_append :
    (p.append q).scale c = (p.scale c).append (q.scale c) := by
  apply Pens.ext <;> funext i <;> cases i <;> rfl

@[simp] theorem scale_push :
    (p.push w x).scale c = (p.scale c).push (c * w) x := scale_append ..

theorem scale_map : (p.map f).scale c = (p.scale c).map f := rfl

theorem scale_scale : (p.scale w).scale c = p.scale (c * w) := by apply Pens.ext <;> simp [mul_assoc]

@[simp] theorem scale_one : p.scale 1 = p := by apply Pens.ext <;> simp

@[simp] theorem empty_nonneg : (empty (L := L)).Nonneg := fun i ↦ i.elim

@[simp] theorem single_nonneg : (single w x).Nonneg ↔ 0 ≤ w := by simp [Pens.Nonneg]

@[simp] theorem map_nonneg : (p.map f).Nonneg ↔ p.Nonneg := .rfl

@[simp] theorem append_nonneg : (p.append q).Nonneg ↔ p.Nonneg ∧ q.Nonneg := by
  simp [Pens.Nonneg, Sum.forall]

@[simp] theorem push_nonneg : (p.push w x).Nonneg ↔ p.Nonneg ∧ 0 ≤ w := by simp [push]
variable {p q w c x f}

theorem Nonneg.map (hp : p.Nonneg) (f : L → M) : (p.map f).Nonneg := hp

theorem Nonneg.scale (hp : p.Nonneg) (hc : 0 ≤ c) : (p.scale c).Nonneg :=
  fun i ↦ mul_nonneg hc (hp i)

theorem Nonneg.append (hp : p.Nonneg) (hq : q.Nonneg) : (p.append q).Nonneg :=
  (append_nonneg ..).mpr ⟨hp, hq⟩

theorem Nonneg.push (hp : p.Nonneg) (hw : 0 ≤ w) (x : L) : (p.push w x).Nonneg :=
  (push_nonneg ..).mpr ⟨hp, hw⟩

theorem Nonneg.reindex (hp : p.Nonneg) (r : κ → ι) : (p.reindex r).Nonneg := fun i ↦ hp (r i)
end Algebra
section Sum
variable [Fintype ι] [Fintype κ]
  (p : Pens ι L) (q : Pens κ L) (w : ℝ) (x : L)

@[simp] theorem mass_empty : (empty (L := L)).mass = 0 := by simp [mass]

@[simp] theorem mass_single : (single w x).mass = w := by simp [mass]

@[simp] theorem mass_map (f : L → M) : (p.map f).mass = p.mass := rfl

@[simp] theorem mass_scale : (p.scale w).mass = w * p.mass := by simp [mass, Finset.mul_sum]

@[simp] theorem mass_append : (p.append q).mass = p.mass + q.mass := by
  simp [mass, Fintype.sum_sum_type]

@[simp] theorem mass_push : (p.push w x).mass = p.mass + w := by simp [push]

@[simp] theorem mass_reindex_equiv (e : κ ≃ ι) : (p.reindex e).mass = p.mass := e.sum_comp _
variable [ValLat L]

theorem loss_eq : p.loss x = ∑ i, p.w i * gap x (p.tgt i) := rfl

@[simp] theorem loss_empty : empty.loss x = 0 := by simp [loss_eq]

@[simp] theorem loss_single (y : L) : (single w y).loss x = w * gap x y := by simp [loss_eq]

@[simp] theorem loss_scale : (p.scale w).loss x = w * p.loss x := by
  simp [loss_eq, Finset.mul_sum, mul_assoc]

@[simp] theorem loss_append : (p.append q).loss x = p.loss x + q.loss x := by
  simp [loss_eq, Fintype.sum_sum_type]

@[simp] theorem loss_push (y : L) : (p.push w y).loss x = p.loss x + w * gap x y := by
  simp [push]

@[simp] theorem loss_reindex_equiv (e : κ ≃ ι) : (p.reindex e).loss x = p.loss x :=
  e.sum_comp (fun i ↦ p.w i * gap x (p.tgt i))

theorem loss_zero {x : L} (h : ∀ i, x ≤ p.tgt i) : p.loss x = 0 := by
  simp [loss_eq, gap_of_le (h _)]

@[simp] theorem loss_bot [OrderBot L] : p.loss ⊥ = 0 := p.loss_zero fun _ ↦ bot_le
end Sum
section Nonneg
variable [Fintype ι] {p q : Pens ι L}

theorem Nonneg.mass_nonneg (hp : p.Nonneg) : 0 ≤ p.mass :=
  Finset.sum_nonneg fun i _ ↦ hp i
variable [ValLat L]

theorem Nonneg.loss_nonneg (hp : p.Nonneg) (x : L) : 0 ≤ p.loss x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (gap_nonneg x (p.tgt i))

theorem Nonneg.loss_mono (hp : p.Nonneg) : Monotone p.loss :=
  fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (gap_mono_left h (p.tgt i)) (hp i)

theorem Nonneg.loss_sub_le (hp : p.Nonneg) (x y : L) :
    p.loss x - p.loss y ≤ p.mass * gap x y := by
  rw [loss_eq, loss_eq, mass, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (gap_triangle ..)) (hp i)

theorem Nonneg.loss_submod (hp : p.Nonneg) (x y : L) :
    p.loss (x ⊓ y) + p.loss (x ⊔ y) ≤ p.loss x + p.loss y := by
  simp only [loss_eq, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (by simpa using gap_sort x y (p.tgt i) (p.tgt i)) (hp i)

theorem Nonneg.loss_change (hp : p.Nonneg) (hw : p.w = q.w) (x : L) :
    p.loss x - q.loss x ≤ ∑ i, p.w i * gap (q.tgt i) (p.tgt i) := by
  rw [loss_eq, loss_eq, ← Finset.sum_sub_distrib, ← hw]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr (gap_triangle ..)) (hp i)

theorem Nonneg.loss_ge (hp : p.Nonneg) (hw : p.w = q.w) (ht : p.tgt ≤ q.tgt) (x : L) :
    q.loss x ≤ p.loss x := by
  rw [loss_eq, loss_eq, ← hw]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (gap_anti_right x (ht i)) (hp i)

theorem loss_sort {w : ι → ℝ} (hw : 0 ≤ w) (a b : ι → L) (x y : L) :
    loss ⟨w, a ⊓ b⟩ (x ⊓ y) + loss ⟨w, a ⊔ b⟩ (x ⊔ y) ≤
      loss ⟨w, a⟩ x + loss ⟨w, b⟩ y := by
  simp only [loss_eq, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (gap_sort x y (a i) (b i)) (hw i)
end Nonneg
section Perturb
variable [ValLat L] [Fintype ι]

private lemma abs_gap_sub (x a b : L) : |gap x a - gap x b| ≤ d1 a b := by
  apply abs_sub_le_iff.mpr
  constructor
  · rw [d1_comm]
    exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_d1 ..)
  · exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_d1 ..)

theorem abs_loss_le (p : Pens ι L) (x : L) {R : ℝ} (h : ∀ a, gap x a ≤ R) :
    |p.loss x| ≤ (∑ i, |p.w i|) * R := by
  rw [loss_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (gap_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem abs_loss_sub_le (p q : Pens ι L) (x : L) {R : ℝ} (h : ∀ a, gap x a ≤ R) :
    |p.loss x - q.loss x| ≤
      ∑ i, (|p.w i| * d1 (p.tgt i) (q.tgt i) + |p.w i - q.w i| * R) := by
  rw [loss_eq, loss_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  apply (abs_sub_le _ (p.w i * gap x (q.tgt i)) _).trans
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (gap_nonneg ..)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_gap_sub ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))
end Perturb
section Interval
variable [ValLat L] [Fintype ι]

lemma loss_map_inf (p : Pens ι L) {x b : L} (h : x ≤ b) :
    (p.map (· ⊓ b)).loss x = p.loss x := by
  simp [loss, ← inf_assoc, inf_eq_left.mpr ((inf_le_left (b := _)).trans h)]

lemma loss_map_sup (p : Pens ι L) {a x : L} (h : a ≤ x) :
    (p.map (· ⊔ a)).loss x = p.loss x - p.loss a := by
  simp only [loss_eq, w_map, tgt_map, ← Finset.sum_sub_distrib, ← mul_sub, gap_eq_sup]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sup_comm (p.tgt i) a, ← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]

lemma loss_map_clamp (p : Pens ι L) {a x b : L} (ha : a ≤ x) (hb : x ≤ b) :
    (p.map (fun y ↦ (y ⊔ a) ⊓ b)).loss x = p.loss x - p.loss a :=
  ((p.map (· ⊔ a)).loss_map_inf hb).trans (p.loss_map_sup ha)
end Interval
section Topology
open Filter
open scoped Topology
variable [TopologicalSpace L] {α : Type*} {p : α → Pens ι L}

lemma tendsto_iff {l : Filter α} {q : Pens ι L} :
    Tendsto p l (𝓝 q) ↔
      Tendsto (fun x ↦ (p x).w) l (𝓝 q.w) ∧ Tendsto (fun x ↦ (p x).tgt) l (𝓝 q.tgt) := by
  have h : Topology.IsInducing (fun p : Pens ι L ↦ (p.w, p.tgt)) := ⟨rfl⟩
  rw [h.tendsto_nhds_iff]
  exact Prod.tendsto_iff ..
variable [TopologicalSpace α]

lemma continuous_iff :
    Continuous p ↔ Continuous (fun x ↦ (p x).w) ∧ Continuous (fun x ↦ (p x).tgt) := by
  simp only [continuous_iff_continuousAt, ContinuousAt, tendsto_iff, forall_and]

lemma continuous_w : Continuous (fun p : Pens ι L ↦ p.w) :=
  (continuous_iff.mp continuous_id).1

lemma continuous_tgt : Continuous (fun p : Pens ι L ↦ p.tgt) :=
  (continuous_iff.mp continuous_id).2

lemma continuous_mk {f : α → ι → ℝ} {g : α → ι → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ mk (f x) (g x)) :=
  continuous_iff.mpr ⟨hf, hg⟩

lemma continuous_single {f : α → ℝ} {g : α → L}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ single (f x) (g x)) := continuous_mk
      (continuous_pi (fun _ ↦ hf)) (continuous_pi (fun _ ↦ hg))

lemma continuous_scale {f : α → ℝ}
    (hp : Continuous p) (hf : Continuous f) :
    Continuous (fun x ↦ (p x).scale (f x)) :=
  continuous_mk (continuous_pi fun i ↦
    hf.mul ((continuous_apply i).comp (continuous_w.comp hp))) (continuous_tgt.comp hp)

lemma continuous_append {q : α → Pens κ L}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun x ↦ (p x).append (q x)) := by
  apply continuous_mk <;> apply continuous_pi
  · rintro (i|i)
    · exact (continuous_apply i).comp (continuous_w.comp hp)
    · exact (continuous_apply i).comp (continuous_w.comp hq)
  · rintro (i|i)
    · exact (continuous_apply i).comp (continuous_tgt.comp hp)
    · exact (continuous_apply i).comp (continuous_tgt.comp hq)

lemma continuous_push {f : α → ℝ} {g : α → L}
    (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (p x).push (f x) (g x)) :=
  continuous_append hp (continuous_single hf hg)

lemma continuous_map [TopologicalSpace M] {f : α → L → M}
    (hp : Continuous p) (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x ↦ (p x).map (f x)) :=
  continuous_mk (continuous_w.comp hp) (continuous_pi fun i ↦
    hf.comp (continuous_id.prodMk ((continuous_apply i).comp (continuous_tgt.comp hp))))

lemma continuous_mass [Fintype ι] (hp : Continuous p) :
    Continuous (fun x ↦ (p x).mass) :=
  continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).comp (continuous_w.comp hp))

lemma continuous_loss [Fintype ι] [ValLat L]
    [ContinuousInf L] [ContinuousLen L] {x : α → L}
    (hp : Continuous p) (hx : Continuous x) :
    Continuous (fun i ↦ (p i).loss (x i)) :=
  continuous_finsetSum _ (fun i _ ↦
    ((continuous_apply i).comp (continuous_w.comp hp)).mul
      (hx.gap ((continuous_apply i).comp (continuous_tgt.comp hp))))
end Topology
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Pens
end
end

-- Pressure.Objective.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {L ι : Type*} [Fintype ι]
section
variable [Min L] [Len L] (D : Deg L ℝ) (p : Pens ι L)

@[simp] lemma reg_penalize {x : L} : (D.penalize p).Reg x ↔ D.Reg x := .rfl

lemma deg_penalize (x : L) : (D.penalize p).deg x = D.deg x - p.loss x := rfl

lemma pObj_eq_score (t : ℝ) (x : L) :
    D.pObj p t x = (D.penalize p).score (-t) x := by
  simp only [pObj, score, deg_penalize]
  ring

lemma P_eq_sSup (t : ℝ) :
    D.P p t = sSup (D.pObj p t '' {x | D.Reg x}) := by
  rw [show D.pObj p t = (D.penalize p).score (-t) from funext (D.pObj_eq_score p t)]
  rfl

lemma popt_iff_opt {t : ℝ} {x : L} :
    D.POpt p t x ↔ (D.penalize p).Opt (-t) x := by
  rw [POpt, pObj_eq_score]
  rfl

lemma pObj_add_width (t s : ℝ) (x : L) :
    D.pObj p (t + s) x = D.pObj p t x + s * len x := by
  simp only [pObj]
  ring

lemma pObj_sub_pObj (t s : ℝ) (x : L) :
    D.pObj p t x - D.pObj p s x = (t - s) * len x := by
  simp only [pObj]
  ring

@[simp] lemma pObj_restrict (r : L → Prop) (t : ℝ) (x : L) :
    (D.restrict r).pObj p t x = D.pObj p t x := rfl

lemma pObj_shift (c t : ℝ) (x : L) :
    (D.shift c).pObj p t x = D.pObj p (t + c) x := by
  simp only [pObj, Deg.shift, plus]
  ring

lemma P_congr {κ : Type*} [Fintype κ]
    {D E : Deg L ℝ} {p : Pens ι L} {q : Pens κ L} {t s : ℝ}
    (reg : ∀ x, D.Reg x ↔ E.Reg x)
    (eq : ∀ x, D.Reg x → D.pObj p t x = E.pObj q s x) :
    D.P p t = E.P q s := by
  rw [P_eq_sSup, P_eq_sSup]
  have h : {x | D.Reg x} = {x | E.Reg x} := Set.ext reg
  rw [← h]
  exact congrArg sSup (Set.EqOn.image_eq eq)

lemma P_shift (c t : ℝ) :
    (D.shift c).P p t = D.P p (t + c) :=
  P_congr (fun _ ↦ .rfl) (fun _ _ ↦ D.pObj_shift ..)

lemma Same.P_eq {D E : Deg L ℝ} (h : D.Same E) (p : Pens ι L) (t : ℝ) :
    D.P p t = E.P p t := by
  refine P_congr h.iff fun x hx ↦ ?_
  rw [pObj, pObj, h.eq hx]

lemma P_loss_congr {κ : Type*} [Fintype κ]
    {p : Pens ι L} {q : Pens κ L} {t : ℝ}
    (h : ∀ x, D.Reg x → p.loss x = q.loss x) :
    D.P p t = D.P q t :=
  P_congr (fun _ ↦ .rfl) (fun x hx ↦ by rw [pObj, pObj, h x hx])
end
section
variable [ValLat L] {κ : Type*} [Fintype κ]
variable (D : Deg L ℝ) (p : Pens ι L) (q : Pens κ L)

private lemma struct_eq {M : Type*} {D E : Deg M ℝ}
    (h : D.Reg = E.Reg) (f : ∀ x, D.deg x = E.deg x) : D = E := by
  replace f := funext f
  cases D; cases E
  cases h; cases f
  rfl

@[simp] lemma penalize_empty : D.penalize .empty = D := by
  refine struct_eq rfl fun _ ↦ ?_
  simp [deg_penalize]

lemma penalize_append : D.penalize (p.append q) = (D.penalize p).penalize q := by
  refine struct_eq rfl fun _ ↦ ?_
  simp [deg_penalize, sub_add_eq_sub_sub]

lemma pObj_empty (t : ℝ) (x : L) :
    D.pObj .empty t x = D.deg x + t * len x := by simp [pObj]

@[simp] lemma P_empty (t : ℝ) : D.P .empty t = D.H (-t) := by simp [P]

lemma pObj_append (t : ℝ) (x : L) :
    D.pObj (p.append q) t x = D.pObj p t x - q.loss x := by
  simp [pObj, sub_add_eq_sub_sub]

lemma pObj_push (w : ℝ) (y : L) (t : ℝ) (x : L) :
    D.pObj (p.push w y) t x = D.pObj p t x - w * gap x y := by
  simp [pObj, sub_add_eq_sub_sub]

lemma pObj_single (w : ℝ) (y : L) (t : ℝ) (x : L) :
    D.pObj (.single w y) t x = D.deg x + t * len x - w * gap x y := by
  simp [pObj]

lemma P_append (t : ℝ) :
    D.P (p.append q) t = (D.penalize p).P q t := by
  simp only [P, penalize_append]

@[simp] lemma P_reindex_equiv (t : ℝ) (e : κ ≃ ι) :
    D.P (p.reindex e) t = D.P p t :=
  D.P_loss_congr fun _ _ ↦ p.loss_reindex_equiv ..

lemma P_push_zero (y : L) (t : ℝ) :
    D.P (p.push 0 y) t = D.P p t :=
  D.P_loss_congr fun _ _ ↦ by simp

lemma P_push_host {y : L} (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (w t : ℝ) :
    D.P (p.push w y) t = D.P p t :=
  D.P_loss_congr fun _ hx ↦ by simp [gap_of_le (hy hx)]

lemma P_map_inf {y : L} (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (t : ℝ) :
    D.P (p.map (· ⊓ y)) t = D.P p t :=
  D.P_loss_congr fun _ hx ↦ p.loss_map_inf (hy hx)

lemma clampedObj_eq (t : ℝ) (a b : L) (R : ℝ) (x : L) :
    D.clampedObj p t a b R x = D.pObj p t x - R * (gap a x + gap x b) := by
  rw [clampedObj, pObj_push, pObj_push, pObj_add_width,
    show gap a x = len a - len x + gap x a from
      sub_eq_iff_eq_add.mp (gap_sub_rev ..)]
  ring

lemma pinCost_pObj (y : L) (t s : ℝ) (x : L) :
    t * len y - D.pObj (.single (t + s) y) t x =
      -D.deg x + t * gap y x + s * gap x y := by
  rw [pObj_single, show gap y x = len y - len x + gap x y from
    sub_eq_iff_eq_add.mp (gap_sub_rev ..)]
  ring
end
section Law
variable [ValLat L] [OrderBot L]
variable {D : Deg L ℝ} {p : Pens ι L}

lemma Law.penalize (h : D.Law) (hp : p.Nonneg) : (D.penalize p).Law where
  sup := h.sup
  inf := h.inf
  bot := h.bot
  deg_bot := by simp [deg_penalize, h.deg_bot]
  supermod {x y} hx hy := by
    simp only [deg_penalize]
    linarith only [h.supermod hx hy, hp.loss_submod x y]

lemma Law.supermod_pObj (h : D.Law) (hp : p.Nonneg)
    (t : ℝ) {x y : L} (hx : D.Reg x) (hy : D.Reg y) :
    D.pObj p t x + D.pObj p t y ≤ D.pObj p t (x ⊓ y) + D.pObj p t (x ⊔ y) := by
  simp only [pObj]
  linarith only [h.supermod hx hy, hp.loss_submod x y, congrArg (t * ·) (len_val x y)]

omit [OrderBot L] in
lemma penalize_increment (D : Deg L ℝ) (hp : p.Nonneg) :
    D.Increment (D.penalize p) (-p.mass) 0 where
  iff _ := .rfl
  lower {x y} _ _ h := by
    rw [deg_penalize, deg_penalize, ← gap_of_ge h]
    linarith only [hp.loss_sub_le y x]
  upper _ _ h := by
    rw [deg_penalize, deg_penalize]
    linarith only [hp.loss_mono h]
variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L]

lemma Good.penalize (h : D.Good) (hp : p.Nonneg) : (D.penalize p).Good where
  toLaw := h.toLaw.penalize hp
  bdd := h.bdd.imp fun _ hc _ hx ↦ (sub_le_self _ (hp.loss_nonneg _)).trans (hc hx)
  host := h.host
  closed := by
    have hf : Continuous (fun x : L × ℝ ↦ (x.1, x.2 + p.loss x.1)) :=
      continuous_fst.prodMk (continuous_snd.add (Pens.continuous_loss continuous_const continuous_fst))
    simp only [reg_penalize, deg_penalize, le_sub_iff_add_le]
    exact h.closed.preimage hf

lemma FullOn.penalize {x : L} (h : D.FullOn x) (hp : p.Nonneg) :
    (D.penalize p).FullOn x where
  toGood := h.toGood.penalize hp
  top := h.top
  le := h.le

lemma Weak.penalize (h : D.Weak) (hp : p.Nonneg) : (D.penalize p).Weak where
  toLaw := h.toLaw.penalize hp
  bdd := h.bdd.imp fun _ hc _ hx ↦ (sub_le_self _ (hp.loss_nonneg _)).trans (hc hx)
  host := h.host
  usc := by
    have hf : Continuous (fun x ↦ -p.loss x) := (Pens.continuous_loss continuous_const continuous_id).neg
    show UpperSemicontinuousOn (fun x ↦ D.deg x - p.loss x) {x | D.Reg x}
    simpa only [sub_eq_add_neg] using h.usc.add hf.continuousOn.upperSemicontinuousOn

lemma Weak.usc_pObj (h : D.Weak) (p : Pens ι L) (t : ℝ) :
    UpperSemicontinuousOn (D.pObj p t) {x | D.Reg x} := by
  have hl : Continuous (fun x : L ↦ t * len x) := continuous_const.mul continuous_len
  have hf : Continuous (fun x ↦ -p.loss x) := (Pens.continuous_loss continuous_const continuous_id).neg
  unfold pObj
  simp only [sub_eq_add_neg]
  exact (h.usc.add hl.continuousOn.upperSemicontinuousOn).add
    hf.continuousOn.upperSemicontinuousOn
end Law

lemma Good.weak [Lattice L] [OrderBot L] [TopologicalSpace L]
    {D : Deg L ℝ} (h : D.Good) : D.Weak where
  toLaw := h.toLaw
  bdd := h.bdd
  host := h.host
  usc := by
    rw [upperSemicontinuousOn_iff_preimage_Ici]
    intro b
    exact ⟨_, h.closed.preimage (continuous_id.prodMk (continuous_const (y := b))),
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- Pressure.Basic.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Deg.Good
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Set
open scoped Topology NNReal
variable {L ι : Type*} {D : Deg L ℝ}

lemma Feasible.restrict [LE L] (h : D.Feasible) {r : L → Prop} (ne : ∃ x, D.Reg x ∧ r x) :
    (D.restrict r).Feasible where
  nonempty := ne
  bdd := h.bdd.imp fun _ hc _ hx ↦ hc hx.1
  host := h.host.imp fun _ hu _ hx ↦ hu hx.1

lemma Weak.feasible [Lattice L] [OrderBot L] [TopologicalSpace L] (h : D.Weak) :
    D.Feasible := ⟨⟨_, h.bot⟩, h.bdd, h.host⟩
variable [ValLat L] [OrderBot L] [LenZero L] [Fintype ι]
variable {x u : L} {p q : Pens ι L} {t s c : ℝ}

private lemma gap_le_len (a b : L) : gap a b ≤ len a :=
  sub_le_self _ (LenZero.nonneg _)

lemma P_push_bot (D : Deg L ℝ) (p : Pens ι L) (w t : ℝ) :
    D.P (p.push w ⊥) t = D.P p (t - w) := by
  apply P_congr (fun _ ↦ .rfl)
  intro x _
  rw [pObj_push, gap_of_ge bot_le, LenZero.len_bot]
  simp only [pObj]
  ring

lemma Law.pObj_bot (h : D.Law) (p : Pens ι L) (t : ℝ) :
    D.pObj p t ⊥ = 0 := by simp [pObj, LenZero.len_bot, h.deg_bot]
namespace Feasible
variable (h : D.Feasible)
include h

lemma penalize (p : Pens ι L) : (D.penalize p).Feasible where
  nonempty := h.nonempty
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    obtain ⟨u, hu⟩ := h.host
    refine ⟨c + (∑ i, |p.w i|) * len u, fun x hx ↦ ?_⟩
    rw [deg_penalize, sub_eq_add_neg]
    exact add_le_add (hc hx) ((neg_le_abs _).trans (p.abs_loss_le x fun _ ↦
      (gap_le_len ..).trans (len_mono (hu hx))))
  host := h.host

lemma pObj_le_P (p : Pens ι L) (t : ℝ) (hx : D.Reg x) :
    D.pObj p t x ≤ D.P p t := by
  rw [pObj_eq_score]
  exact (h.penalize p).score_le_H _ hx

lemma P_le_iff : D.P p t ≤ c ↔ ∀ x, D.Reg x → D.pObj p t x ≤ c := by
  simp only [P, (h.penalize p).H_le_iff, reg_penalize, pObj_eq_score]

lemma lt_P_iff : c < D.P p t ↔ ∃ x, D.Reg x ∧ c < D.pObj p t x := by
  simp [← not_le, h.P_le_iff]

lemma popt_iff : D.POpt p t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.pObj p t y ≤ D.pObj p t x := by
  simp only [popt_iff_opt, (h.penalize p).opt_iff, reg_penalize, pObj_eq_score]

lemma P_nonneg (h' : D.Law) (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t := by
  simpa only [h'.pObj_bot] using h.pObj_le_P p t h'.bot

lemma monotone_P (p : Pens ι L) : Monotone (D.P p) :=
  fun _ _ hst ↦ (h.penalize p).antitone_H (neg_le_neg hst)

lemma convexOn_P (p : Pens ι L) : ConvexOn ℝ univ (D.P p) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb hab
  simpa only [P, smul_neg, ← neg_add] using
    (h.penalize p).convexOn_H.2 (mem_univ (-s)) (mem_univ (-t)) ha hb hab

lemma lipschitz_P' (p : Pens ι L) {k : ℝ≥0} (hk : ∀ x, D.Reg x → len x ≤ k) :
    LipschitzWith k (D.P p) := by
  simpa only [mul_one] using! ((h.penalize p).lipschitz_H' hk).comp LipschitzWith.id.neg

lemma lipschitz_P (p : Pens ι L) (hu : ∀ x, D.Reg x → x ≤ u) :
    LipschitzWith (len u).toNNReal (D.P p) :=
  h.lipschitz_P' p fun x hx ↦ (len_mono (hu x hx)).trans (Real.le_coe_toNNReal _)

lemma continuous_P (p : Pens ι L) : Continuous (D.P p) :=
  (h.penalize p).continuous_H.comp continuous_id.neg
section Compare
variable {κ : Type*} [Fintype κ] {q' : Pens κ L}

lemma add_P_le_iff {M : Type*} [ValLat M] [OrderBot M] [LenZero M] {E : Deg M ℝ}
    (g : E.Feasible) {r : Pens κ M} :
    D.P p t + E.P r s ≤ c ↔
      ∀ x, D.Reg x → ∀ y, E.Reg y → D.pObj p t x + E.pObj r s y ≤ c := by
  simp only [← le_sub_iff_add_le, h.P_le_iff]
  simp only [le_sub_comm (a := D.pObj _ _ _), g.P_le_iff]

lemma P_le_of_pObj (le : ∀ x, D.Reg x → D.pObj p t x ≤ D.pObj q' s x) :
    D.P p t ≤ D.P q' s :=
  h.P_le_iff.mpr fun x hx ↦ (le x hx).trans (h.pObj_le_P _ _ hx)

lemma P_le_of_loss (le : ∀ x, D.Reg x → q'.loss x ≤ p.loss x) (t : ℝ) :
    D.P p t ≤ D.P q' t :=
  h.P_le_of_pObj fun x hx ↦ sub_le_sub_left (le x hx) _

lemma sub_P_le_of_pObj (le : ∀ x, D.Reg x → D.pObj p t x - D.pObj q' s x ≤ c) :
    D.P p t - D.P q' s ≤ c :=
  sub_le_iff_le_add.mpr (h.P_le_iff.mpr fun x hx ↦ sub_le_iff_le_add.mp
    ((sub_le_sub_left (h.pObj_le_P _ _ hx) _).trans (le x hx)))

lemma sub_P_le_of_loss (le : ∀ x, D.Reg x → q'.loss x - p.loss x ≤ c) (t : ℝ) :
    D.P p t - D.P q' t ≤ c :=
  h.sub_P_le_of_pObj fun x hx ↦ by simpa only [pObj, sub_sub_sub_cancel_left] using le x hx

lemma abs_sub_P_le_of_pObj (le : ∀ x, D.Reg x → |D.pObj p t x - D.pObj q' s x| ≤ c) :
    |D.P p t - D.P q' s| ≤ c :=
  abs_sub_le_iff.mpr ⟨h.sub_P_le_of_pObj fun x hx ↦ (abs_sub_le_iff.mp (le x hx)).1,
    h.sub_P_le_of_pObj fun x hx ↦ (abs_sub_le_iff.mp (le x hx)).2⟩

lemma P_change (hp : p.Nonneg) (hw : p.w = q.w) (t : ℝ) :
    D.P q t - D.P p t ≤ ∑ i, p.w i * gap (q.tgt i) (p.tgt i) :=
  h.sub_P_le_of_loss (fun _ _ ↦ hp.loss_change hw _) t

lemma P_mono (hp : p.Nonneg) (hw : p.w = q.w) (ht : p.tgt ≤ q.tgt) (t : ℝ) :
    D.P p t ≤ D.P q t :=
  h.P_le_of_loss (fun _ _ ↦ hp.loss_ge hw ht _) t

lemma P_anti (hw : p.w ≤ q.w) (ht : p.tgt = q.tgt) (t : ℝ) :
    D.P q t ≤ D.P p t := by
  refine h.P_le_of_loss (fun x _ ↦ ?_) t
  rw [Pens.loss_eq, Pens.loss_eq, ht]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (gap_nonneg ..)

lemma P_append_le (p : Pens ι L) (hq : q'.Nonneg) (t : ℝ) :
    D.P (p.append q') t ≤ D.P p t :=
  h.P_le_of_loss (fun x _ ↦ by simp [hq.loss_nonneg]) t

lemma le_P_append (p : Pens ι L) (hq : q'.Nonneg) (t : ℝ) :
    D.P p (t - q'.mass) ≤ D.P (p.append q') t := by
  refine h.P_le_of_pObj fun x _ ↦ ?_
  have hl : q'.loss x ≤ q'.mass * len x := by
    simpa only [gap_of_ge bot_le, Pens.loss_bot, LenZero.len_bot, sub_zero] using
      hq.loss_sub_le x ⊥
  rw [pObj_append, pObj, pObj]
  linarith only [hl]

lemma P_le_H (hp : p.Nonneg) (t : ℝ) : D.P p t ≤ D.H (-t) := by
  rw [← P_empty]
  exact h.P_le_of_loss (fun x _ ↦ by simp [hp.loss_nonneg]) t

lemma H_le_P (hp : p.Nonneg) (t : ℝ) : D.H (p.mass - t) ≤ D.P p t := by
  simpa only [P_empty, neg_sub, P_append, penalize_empty] using h.le_P_append .empty hp t
variable {w : ℝ}

lemma P_push_le (p : Pens ι L) (hw : 0 ≤ w) (a : L) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P p t :=
  h.P_append_le p ((Pens.single_nonneg w a).mpr hw) t

lemma le_P_push (p : Pens ι L) (hw : 0 ≤ w) (a : L) (t : ℝ) :
    D.P p (t - w) ≤ D.P (p.push w a) t := by
  simpa only [Pens.mass_single, Pens.push] using h.le_P_append p ((Pens.single_nonneg w a).mpr hw) t

lemma P_push_change (p : Pens ι L) (hw : 0 ≤ w) (a b : L) (t : ℝ) :
    D.P (p.push w a) t - D.P (p.push w b) t ≤ w * gap a b := by
  refine h.sub_P_le_of_loss (fun x _ ↦ ?_) t
  rw [Pens.loss_push, Pens.loss_push, add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (gap_triangle ..)) hw

lemma P_push_mono (p : Pens ι L) (hw : 0 ≤ w) {a b : L} (hab : a ≤ b) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P (p.push w b) t := by
  simpa [gap_of_le hab] using h.P_push_change p hw a b t

lemma P_push_anti (p : Pens ι L) {v : ℝ} (hw : v ≤ w) (a : L) (t : ℝ) :
    D.P (p.push w a) t ≤ D.P (p.push v a) t := by
  refine h.P_anti (p := p.push v a) (q := p.push w a) ?_ rfl t
  rintro (i|_)
  · exact le_rfl
  · exact hw
end Compare
section Restrict
variable {r r' : L → Prop}

lemma P_restrict_le (ne : ∃ x, D.Reg x ∧ r x) (p : Pens ι L) (t : ℝ) :
    (D.restrict r).P p t ≤ D.P p t :=
  (h.restrict ne).P_le_iff.mpr fun _ hx ↦ h.pObj_le_P _ _ hx.1

lemma P_restrict_mono (ne : ∃ x, D.Reg x ∧ r x)
    (le : ∀ x, D.Reg x → r x → r' x) (p : Pens ι L) (t : ℝ) :
    (D.restrict r).P p t ≤ (D.restrict r').P p t := by
  have g := h.restrict (r := r') (ne.imp fun _ hw ↦ ⟨hw.1, le _ hw.1 hw.2⟩)
  exact (h.restrict ne).P_le_iff.mpr fun _ hx ↦ g.pObj_le_P _ _ ⟨hx.1, le _ hx.1 hx.2⟩

lemma P_restrict_opt (hx : D.POpt p t x) (hr : r x) :
    (D.restrict r).P p t = D.P p t := by
  have ne : ∃ x, D.Reg x ∧ r x := ⟨x, hx.1, hr⟩
  apply (h.P_restrict_le ne p t).antisymm
  exact hx.2 ▸ (h.restrict ne).pObj_le_P p t ⟨hx.1, hr⟩

lemma pObj_le_P_restrict (p : Pens ι L) (t : ℝ) (hx : D.Reg x) (hr : r x) :
    D.pObj p t x ≤ (D.restrict r).P p t :=
  (h.restrict (r := r) ⟨x, hx, hr⟩).pObj_le_P p t ⟨hx, hr⟩

lemma P_restrict_le_iff (ne : ∃ x, D.Reg x ∧ r x) :
    (D.restrict r).P p t ≤ c ↔ ∀ x, D.Reg x → r x → D.pObj p t x ≤ c := by
  rw [(h.restrict ne).P_le_iff]
  exact forall_congr' fun _ ↦ and_imp

lemma lt_P_restrict_iff (ne : ∃ x, D.Reg x ∧ r x) :
    c < (D.restrict r).P p t ↔ ∃ x, D.Reg x ∧ r x ∧ c < D.pObj p t x := by
  simp [← not_le, h.P_restrict_le_iff ne]
end Restrict

lemma abs_P_sub_P_le {R : ℝ} (hR : ∀ x, D.Reg x → len x ≤ R)
    (p q : Pens ι L) (s t : ℝ) :
    |D.P p s - D.P q t| ≤
      |s - t| * R + ∑ i, (|p.w i| * d1 (p.tgt i) (q.tgt i) + |p.w i - q.w i| * R) := by
  refine h.abs_sub_P_le_of_pObj fun x hx ↦ ?_
  rw [pObj, pObj, sub_sub_sub_comm, add_sub_add_left_eq_sub, ← sub_mul]
  refine (abs_sub ..).trans (add_le_add ?_ (p.abs_loss_sub_le q x fun _ ↦
    (gap_le_len ..).trans (hR x hx)))
  rw [abs_mul, abs_of_nonneg (LenZero.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hR x hx) (abs_nonneg _)
variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L] {α : Type*}

lemma tendsto_P {l : Filter α} {f : α → Pens ι L} {g : α → ℝ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ D.P (f i) (g i)) l (𝓝 (D.P p t)) := by
  obtain ⟨u, hu⟩ := h.host
  let r : Pens ι L × ℝ → ℝ := fun z ↦
    |z.2 - t| * len u +
      ∑ i, (|z.1.w i| * d1 (z.1.tgt i) (p.tgt i) + |z.1.w i - p.w i| * len u)
  have hr : Continuous r := by
    unfold r d1
    refine Continuous.add ((continuous_snd.sub continuous_const).abs.mul continuous_const) (continuous_finsetSum _ fun i _ => ?_)
    have hw : Continuous (fun z : Pens ι L × ℝ => z.1.w i) :=
      (continuous_apply i).comp (Pens.continuous_w.comp continuous_fst)
    have ht : Continuous (fun z : Pens ι L × ℝ => z.1.tgt i) :=
      (continuous_apply i).comp (Pens.continuous_tgt.comp continuous_fst)
    exact (hw.abs.mul ((ht.gap continuous_const).add (continuous_const.gap ht))).add
      ((hw.sub continuous_const).abs.mul continuous_const)
  have hz : r (p, t) = 0 := by simp [r]
  rw [tendsto_iff_dist_tendsto_zero]
  have tend : Tendsto (fun i ↦ r (f i, g i)) l (𝓝 0) := by
    rw [← hz]
    exact (hr.tendsto _).comp (hf.prodMk_nhds hg)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) tend
  rw [Real.dist_eq]
  exact h.abs_P_sub_P_le (fun _ hx ↦ len_mono (hu hx)) _ _ _ _

lemma continuous_P' [TopologicalSpace α] {f : α → Pens ι L} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i ↦ D.P (f i) (g i)) :=
  continuous_iff_continuousAt.mpr fun i ↦ h.tendsto_P (hf.tendsto i) (hg.tendsto i)
end Feasible
variable [TopologicalSpace L]
namespace Good
variable (h : D.Good)
include h

lemma pObj_le_P (p : Pens ι L) (t : ℝ) (hx : D.Reg x) :
    D.pObj p t x ≤ D.P p t := h.feasible.pObj_le_P p t hx

lemma P_le_iff : D.P p t ≤ c ↔ ∀ x, D.Reg x → D.pObj p t x ≤ c :=
  h.feasible.P_le_iff

lemma lt_P_iff : c < D.P p t ↔ ∃ x, D.Reg x ∧ c < D.pObj p t x :=
  h.feasible.lt_P_iff

lemma popt_iff : D.POpt p t x ↔ D.Reg x ∧ ∀ y, D.Reg y → D.pObj p t y ≤ D.pObj p t x :=
  h.feasible.popt_iff

lemma P_nonneg (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t := h.feasible.P_nonneg h.toLaw p t

lemma monotone_P (p : Pens ι L) : Monotone (D.P p) := h.feasible.monotone_P p

lemma convexOn_P (p : Pens ι L) : ConvexOn ℝ univ (D.P p) := h.feasible.convexOn_P p

lemma continuous_P (p : Pens ι L) : Continuous (D.P p) := h.feasible.continuous_P p
variable [ContinuousInf L] [ContinuousLen L] {α : Type*}

lemma tendsto_P {l : Filter α} {f : α → Pens ι L} {g : α → ℝ}
    (hf : Tendsto f l (𝓝 p)) (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ D.P (f i) (g i)) l (𝓝 (D.P p t)) := h.feasible.tendsto_P hf hg

lemma continuous_P' [TopologicalSpace α] {f : α → Pens ι L} {g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i ↦ D.P (f i) (g i)) := h.feasible.continuous_P' hf hg

omit [LenZero L] in
lemma closed_pObj :
    IsClosed {z : Pens ι L × ℝ × L × ℝ |
      D.Reg z.2.2.1 ∧ z.2.2.2 ≤ D.pObj z.1 z.2.1 z.2.2.1} := by
  have c : Continuous (fun z : Pens ι L × ℝ × L × ℝ ↦
      (z.2.2.1, z.2.2.2 + z.1.loss z.2.2.1 - z.2.1 * len z.2.2.1)) := by
    have hx : Continuous (fun z : Pens ι L × ℝ × L × ℝ => z.2.2.1) := by fun_prop
    exact hx.prodMk (((by fun_prop : Continuous (fun z : Pens ι L × ℝ × L × ℝ => z.2.2.2)).add
      (Pens.continuous_loss continuous_fst hx)).sub
      ((by fun_prop : Continuous (fun z : Pens ι L × ℝ × L × ℝ => z.2.1)).mul (continuous_lenP.comp hx)))
  simp only [pObj, le_sub_iff_add_le, ← sub_le_iff_le_add]
  exact h.closed.preimage c

omit [LenZero L] in
lemma usc_pObj {l : Filter α} [l.NeBot] {f : α → Pens ι L} {g : α → ℝ}
    {z : α → L} {v : α → ℝ}
    (tf : Tendsto f l (𝓝 p)) (tg : Tendsto g l (𝓝 t)) (tz : Tendsto z l (𝓝 x))
    (tv : Tendsto v l (𝓝 c))
    (hz : ∀ᶠ i in l, D.Reg (z i) ∧ v i ≤ D.pObj (f i) (g i) (z i)) :
    D.Reg x ∧ c ≤ D.pObj p t x :=
  h.closed_pObj.mem_of_tendsto
    (tf.prodMk_nhds (tg.prodMk_nhds (tz.prodMk_nhds tv))) hz

lemma isClosed_popt :
    IsClosed {z : Pens ι L × ℝ × L | D.POpt z.1 z.2.1 z.2.2} := by
  have c : Continuous (fun z : Pens ι L × ℝ × L ↦
      (z.1, z.2.1, z.2.2, D.P z.1 z.2.1)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.prodMk
      (h.continuous_P' continuous_fst continuous_snd.fst)))
  convert h.closed_pObj.preimage c using 1
  ext z
  change _ ∧ _ ↔ _ ∧ _
  exact and_congr_right fun hx ↦ (h.pObj_le_P _ _ hx).ge_iff_eq.symm

lemma popt_limit {l : Filter α} [l.NeBot] {f : α → Pens ι L} {g : α → ℝ}
    {z : α → L}
    (tf : Tendsto f l (𝓝 p)) (tg : Tendsto g l (𝓝 t)) (tz : Tendsto z l (𝓝 x))
    (hz : ∀ᶠ i in l, D.POpt (f i) (g i) (z i)) :
    D.POpt p t x :=
  h.isClosed_popt.mem_of_tendsto (tf.prodMk_nhds (tg.prodMk_nhds tz)) hz
end Good

lemma FullOn.lipschitz_P (h : D.FullOn u) (p : Pens ι L) :
    LipschitzWith (len u).toNNReal (D.P p) :=
  h.feasible.lipschitz_P p fun _ ↦ h.le

lemma Weak.P_nonneg (h : D.Weak) (p : Pens ι L) (t : ℝ) : 0 ≤ D.P p t :=
  h.feasible.P_nonneg h.toLaw p t
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end
