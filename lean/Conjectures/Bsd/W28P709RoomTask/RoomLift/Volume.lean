import Conjectures.Bsd.W28P709RoomTask.RoomLift.Cloth

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09 Volume estimates, law assembly, deletion and the basic sky. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomMegaC07C08 (KNet DiagAlgebra PriceTheory
  PriceSpec CoreTheory KernelPriceBasic AlgebraTheory SectionTheory RectangleTheory cohCell)
open Conjectures.Bsd.LowerWaveFV1 (PacketBound)
open Filter MeasureTheory Topology
open Conjectures.Bsd.RadcomMegaC07C08.KernelExt (diag)
open scoped Classical

namespace Conjectures.Bsd.SeedC03.Coh.Reg
variable {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] [TensorPressureTheory]
    {A B : W.C.Ob} {x y : W.G.Cut} (hx : W.Reg A x) (hy : W.Host B y)
include hx hy
lemma cap_mul_left (t : ℝ) :
    W.cap (A * B) (x * y) t =
      ∫ z, W.cap B y (t + z) ∂(W.slope (W.pre A x)).μ := by
  simpa only [cap,Deg.cap_eq_P,Pens.map_empty] using
    hx.P_le_mul_left hy Pens.empty_nonneg (by simp) t



end Conjectures.Bsd.SeedC03.Coh.Reg

/- C09/Volume/CapTools -/
namespace Conjectures.Bsd.SeedC03.Coh

open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory

variable {W : Coh} {A B : W.C.Ob} {x y : W.G.Cut} {t : ℝ}
section
variable [W.Metric]

lemma Clear.cap_exact (hx : W.Clear A x) (ht : 0 ≤ t) :
    W.cap A x t = t * len x := by
  refine (hx.neutral.cap_le_mul x ht).antisymm ?_
  simpa [hx.eq] using hx.reg.le_cap le_rfl t

lemma Reg.call_slope_pre (hx : W.Reg A x) (t : ℝ) :
    (W.slope (W.pre A x)).call t = W.cap A x (-t) := by
  rw [hx.bundle_pre.slope_call, hx.cap_eq, neg_neg]

lemma Reg.upper_pre (hx : W.Reg A x) (hz : W.cap A x 0 = 0) :
    (W.slope (W.pre A x)).Upper 0 := by
  rw [SLaw.upper_iff, hx.call_slope_pre, neg_zero]
  exact hz

variable [W.Strict]

lemma Reg.slope_cell_as_pre (hx : W.Reg A x) (hy : W.Reg A y) (l : x ≤ y) :
    W.slope (W.cell A x y) = W.slope (W.pre (W.post A x) (((W.η.ob A).proj x).map y)) := by
  have r := hx.integral_proj.reg_map hy
  apply SLaw.call_ext
  intro t
  rw [r.call_slope_pre, ← hx.eta_proj, hx.cap_post_proj hy l,
    (hx.cell hy l).slope_call, neg_neg]

lemma Reg.mul_cap_le (hx : W.Reg A x) (hb : W.Bundle B) (y : W.G.Cut)
    {s t : ℝ} (h : (s-t)*len x ≤ W.deg A x) :
    len x * W.cap B y s ≤ W.cap (A*B) (x*y) t := by
  obtain ⟨z, r, l, e⟩ := hb.exists_cap y s
  refine le_trans ?_ ((hx.mul r).le_cap (mul_le_mul_right l x) t)
  rw [hx.deg_mul r, Cut.len_mul hx.le r.le, ← e]
  linarith only [mul_le_mul_of_nonneg_right h z.len_nonneg]

lemma Reg.mul_cap_le_right (hx : W.Reg A x) (hy : W.Host B y)
    {s t : ℝ} (h : (s-t)*len x ≤ W.deg A x) :
    len x * W.cap B y s ≤ W.cap (B*A) (y*x) t := by
  rw [hx.toHost.cap_swap hy]
  exact hx.mul_cap_le hy.bundle y h

variable [W.TiltCompat] [TensorPressureTheory]

lemma Clear.cap_mul (hx : W.Clear A x) (hy : W.Host B y) (t : ℝ) :
    W.cap (A*B) (x*y) t = len x * W.cap B y t := by
  refine le_antisymm ?_ (hx.reg.mul_cap_le hy.bundle y (by simp [hx.eq]))
  simpa [hx.neutral.cap_zero] using hx.reg.cap_mul_le_left hy 0 t

/-- Submultiplicativity of normalized capacity at a common width, on cuts
with nonpositive slopes. -/
lemma Reg.cap_mul_ratio (hx : W.Reg A x) (hy : W.Host B y)
    (a : W.cap A x 0 = 0) (b : W.cap B y 0 = 0) (ht : 0 ≤ t) :
    t * W.cap (A*B) (x*y) t ≤ W.cap A x t * W.cap B y t := by
  rw [hx.cap_mul_left hy,
    show W.cap A x t = (W.slope (W.pre A x)).call (-t) by rw [hx.call_slope_pre, neg_neg],
    SLaw.call, ← integral_mul_const, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (.of_forall fun _ => mul_nonneg ht (hy.bundle.cap_nonneg ..))
    ((SLaw.call_int ..).mul_const _) ?_
  filter_upwards [show ∀ᵐ z ∂(W.slope (W.pre A x)).μ, z ≤ 0 from hx.upper_pre a]
    with z hz
  rcases le_total (t+z) 0 with h | h
  · rw [max_eq_right (by linarith : z - -t ≤ 0), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ht ((hy.bundle.monotone_cap y h).trans_eq b)
  rw [show z - -t = t+z by ring, max_eq_left h]
  obtain ⟨u, r, l, e⟩ := hy.bundle.exists_cap y (t+z)
  rw [← e]
  have d := (r.le_cap l 0).trans_eq b
  rw [zero_mul, add_zero] at d
  linarith only [mul_le_mul_of_nonneg_left (r.le_cap l t) h,
    mul_nonneg_of_nonpos_of_nonpos hz d]

end

/-- Closed initial segment for capacity, parameterized by width. -/
def capHi (W : Coh) (A : W.C.Ob) (x : W.G.Cut) (t : ℝ) : W.G.Cut :=
  ((W.D A).restrict (· ≤ x)).hi (-t)

lemma capHi_full (W : Coh) (A : W.C.Ob) (t : ℝ) :
    W.capHi A (W.η.ob A).full t = W.hi A (-t) := by
  have e : (W.D A).restrict (· ≤ (W.η.ob A).full) = W.D A :=
    Deg.ext (fun _ => ⟨And.left, fun h => ⟨h, (show W.Reg _ _ from h).le⟩⟩) (fun _ => rfl)
  rw [capHi, e]

variable [W.Metric]

namespace Bundle
variable (ha : W.Bundle A)
include ha

lemma reg_capHi (x : W.G.Cut) (t : ℝ) : W.Reg A (W.capHi A x t) :=
  ((ha.good.restrict_le x).hi_reg _).1

lemma capHi_le (x : W.G.Cut) (t : ℝ) : W.capHi A x t ≤ x :=
  ((ha.good.restrict_le x).hi_reg _).2

lemma capHi_eq (x : W.G.Cut) (t : ℝ) :
    W.deg A (W.capHi A x t) + t * len (W.capHi A x t) = W.cap A x t := by
  rw [← sub_neg_eq_add, ← neg_mul]
  exact ((ha.good.restrict_le x).hi_opt _).2

lemma le_capHi (hy : W.Reg A y) (l : y ≤ x)
    (e : W.cap A x t ≤ W.deg A y + t * len y) : y ≤ W.capHi A x t := by
  apply (ha.good.restrict_le x).le_hi (t := -t)
  refine ⟨⟨hy,l⟩, ?_⟩
  have h := (hy.le_cap l t).antisymm e
  rw [← sub_neg_eq_add, ← neg_mul] at h
  exact h

lemma cap_tangent (x : W.G.Cut) (s t : ℝ) :
    (t-s)*len (W.capHi A x s) ≤ W.cap A x t - W.cap A x s := by
  linarith only [ha.capHi_eq x s, (ha.reg_capHi x s).le_cap (ha.capHi_le x s) t]

end Bundle

lemma Integral.map_capHi {f : W.G.Arr} (h : W.Integral A B f)
    (l : f.map x ≤ y) (t : ℝ) : f.map (W.capHi A x t) ≤ W.capHi B y t := by
  have a := h.left.reg_capHi x t
  have b := h.right.reg_capHi y t
  have al := h.left.capHi_le x t
  have bl := h.right.capHi_le y t
  refine le_sup_right.trans (h.right.le_capHi (b.sup (h.reg_map a))
    (sup_le bl ((f.map_mono al).trans l)) ?_)
  have u := h.score_le a b (-t)
  simp only [Deg.score, D_deg, neg_mul, sub_neg_eq_add] at u
  linarith only [u, h.left.capHi_eq x t, h.right.capHi_eq y t,
    (a.inf (h.reg_comap b)).le_cap (inf_le_left.trans al) t]

lemma Bundle.capHi_mono (ha : W.Bundle A) (l : x ≤ y) (t : ℝ) :
    W.capHi A x t ≤ W.capHi A y t := by
  have e := (W.integral_id ha).map_capHi (x := x) (y := y)
    (by rw [Ob.map_id]; exact inf_le_left.trans l) t
  rwa [Ob.map_id, inf_eq_left.mpr (ha.reg_capHi x t).le] at e

variable [W.Strict]

lemma Reg.capHi_pre (hx : W.Reg A x) (t : ℝ) :
    W.capHi A x t = ((W.η.ob A).incl x).map (W.hi (W.pre A x) (-t)) := by
  rw [← hx.eta_inc]
  exact (hx.pull_hi_pre (-t)).symm

lemma Reg.len_capHi (hx : W.Reg A x) (t : ℝ) :
    len (W.capHi A x t) = (W.slope (W.pre A x)).μ.real (Set.Ici (-t)) := by
  rw [hx.capHi_pre, (Ob.mono_incl ..).len_map, hx.bundle_pre.slope_Ici]
  rw [Ob.src_incl, ← hx.eta_pre]
  exact hx.bundle_pre.hi_le_full _

variable [W.TensorCompat]

lemma Reg.capHi_mul (hx : W.Reg A x) (hy : W.Reg B y) (s t : ℝ) :
    W.capHi A x s * W.capHi B y t ≤ W.capHi (A*B) (x*y) (s+t) := by
  have i := hx.integral_incl
  have j := hy.integral_incl
  have k := i.mul j
  have e := k.map_capHi (x := (W.η.ob (W.pre A x * W.pre B y)).full) (y := x*y)
    (by rw [Arr.map_full k.on.src, Arr.im_mul, Ob.im_incl hx.le, Ob.im_incl hy.le]) (s+t)
  rw [capHi_full, neg_add] at e
  rw [hx.capHi_pre, hy.capHi_pre, ← Arr.map_mul_cut]
  · exact (Arr.map_mono _ (TensorCompat.hi_mul hx.bundle_pre hy.bundle_pre _ _)).trans e
  · rw [i.on.src]; exact hx.bundle_pre.hi_le_full _
  · rw [j.on.src]; exact hy.bundle_pre.hi_le_full _

end Conjectures.Bsd.SeedC03.Coh

/- C09/Volume/CapDrop -/
namespace Conjectures.Bsd.SeedC03.Coh

open Conjectures.Bsd.SeedC03.Sheet Ob Cut Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {x y u v z : W.G.Cut}

/-- Image in the quotient by a first-factor cut. -/
def outMap (W : Coh) (A B : W.C.Ob) (x : W.G.Cut) : W.G.Arr :=
  (W.η.ob A).proj x * (W.η.ob B).id

lemma Reg.out_integral (hx : W.Reg A x) (b : W.Bundle B) :
    W.Integral (A*B) (W.post A x * B) (W.outMap A B x) :=
  hx.integral_proj.mul (W.integral_id b)

omit [W.Strict] in
lemma outMap_rect (W : Coh) {A B : W.C.Ob} {u v : W.G.Cut}
    (x : W.G.Cut) (hu : u ≤ (W.η.ob A).full) (hv : v ≤ (W.η.ob B).full) :
    (W.outMap A B x).map (u*v) = ((W.η.ob A).proj x).map u * v :=
  Arr.map_mul_id (by rwa [Ob.src_proj]) hv

omit [W.Strict] in
lemma Reg.out_ker (hx : W.Reg A x) (B : W.C.Ob) :
    (W.outMap A B x).ker = x * (W.η.ob B).full := by
  rw [outMap, ker_mul_id, Ob.ker_proj hx.le]

variable [W.Metric]

lemma Reg.out_drop (hx : W.Reg A x) (b : W.Bundle B) (z t) :
    W.cap (A*B) z t - W.cap (A*B) (z ⊓ x*(W.η.ob B).full) t ≤
      W.cap (W.post A x*B) ((W.outMap A B x).map z) t := by
  rw [← hx.out_ker, sub_le_iff_le_add']
  exact (hx.out_integral b).cap_le z t

section
variable [W.TiltCompat] [TensorPressureTheory]

/-- Project the layer on the left; on the right use y adjusted by the
rectangle increment. -/
lemma Reg.out_layer (hx : W.Reg A x) (hu : W.Reg A u) (l : x ≤ u) (hy : W.Host B y)
    (h : z ≤ u * (W.η.ob B).full) (r : z ≤ (W.η.ob A).cross (W.η.ob B) x y) (t : ℝ) :
    W.cap (A*B) z t - W.cap (A*B) (z ⊓ x*(W.η.ob B).full) t ≤
      ∫ s, W.cap B y (t+s) ∂(W.slope (W.cell A x u)).μ := by
  have k := le_inf h r
  rw [mul_inf_cross hu.le hx.le le_rfl hy.le,
    inf_eq_right.mpr l, inf_eq_right.mpr hy.le] at k
  have m := (W.outMap A B x).map_mono k
  rw [Arr.map_sup, ← hx.out_ker, map_ker, bot_sup_eq, W.outMap_rect x hu.le hy.le] at m
  rw [hx.slope_cell_as_pre hu l,
    ← (hx.integral_proj.reg_map hu).cap_mul_left hy]
  exact (hx.out_drop hy.bundle z t).trans
    ((hx.bundle_post.mul hy.bundle).cap_mono m t)

/-- Clear projection: used in the internal-block comparison. -/
lemma Clear.out_compare (hx : W.Clear A x) (hy : W.Host B y)
    (h : z ≤ (W.η.ob A).full * y) {s t} (l : s ≤ t) :
    W.cap (A*B) z t - W.cap (A*B) (z ⊓ x*(W.η.ob B).full) t ≤
      W.r A * W.cap B y s + (t-s) * (len z - len (z ⊓ x*(W.η.ob B).full)) := by
  let M := (W.outMap A B x).map z
  have m : M ≤ (W.η.ob (W.post A x)).full * y := by
    refine ((W.outMap A B x).map_mono h).trans ?_
    rw [W.outMap_rect x le_rfl hy.le, hx.reg.eta_post]
    exact mul_le_mul' ((Arr.map_le_full ..).trans (by rw [Ob.tgt_proj])) le_rfl
  have e : len M = len z - len (z ⊓ x*(W.η.ob B).full) := by
    rw [← hx.reg.out_ker]
    apply Arr.len_map
    rw [(hx.reg.out_integral hy.bundle).on.src, W.η.ob_mulT]
    exact h.trans (mul_le_full le_rfl hy.le)
  refine (hx.reg.out_drop hy.bundle z t).trans ?_
  have b := hx.reg.bundle_post.mul hy.bundle
  have low := b.cap_mono m s
  rw [hx.neutral_post.clear_full.cap_mul hy] at low
  rw [← e]
  have size : len (W.η.ob (W.post A x)).full ≤ W.r A := by
    change W.r _ ≤ _
    rw [hx.reg.r_post]
    exact sub_le_self _ x.len_nonneg
  have high := low.trans (mul_le_mul_of_nonneg_right size (hy.bundle.cap_nonneg ..))
  linarith only [high, b.antitone_sub_cap M l]

end

lemma Reg.cap_image_le (hx : W.Reg A x) (hu : W.Reg A u) (l : x ≤ u) {t c}
    (h : ∀ v, W.Reg A v → x ≤ v → v ≤ u →
      W.deg A v + t * len v ≤ c + (W.deg A x + t * len x)) :
    W.cap (W.post A x) (((W.η.ob A).proj x).map u) t ≤ c := by
  rw [← hx.eta_proj, hx.cap_post_proj hu l, hx.H_cell hu l, sub_le_iff_le_add]
  refine (hx.segment hu l).H_le_iff.mpr ?_
  rintro v ⟨r,vl,vu⟩
  simpa only [Deg.score, D_deg, neg_mul, sub_neg_eq_add] using h v r vl vu

lemma Reg.cap_image (hx : W.Reg A x) (hu : W.Reg A u) (l : x ≤ u) (t) :
    W.cap (W.post A x) (((W.η.ob A).proj x).map u) t ≤
      W.cap A u t - (W.deg A x + t * len x) :=
  hx.cap_image_le hu l fun _ r _ k => by rw [sub_add_cancel]; exact r.le_cap k t

/-- Project modulo an optimizer on the intersection with a clear slot.
The image still has nonpositive slopes. -/
lemma Reg.cap_image_zero (hx : W.Reg A x) (hu : W.Reg A u) (hy : W.Clear A y)
    (l : x ≤ u ⊓ y) {t} (ht : 0 ≤ t)
    (e : W.deg A x + t * len x = W.cap A (u ⊓ y) t) :
    W.cap (W.post A x) (((W.η.ob A).proj x).map u) 0 = 0 := by
  refine le_antisymm (hx.cap_image_le hu (l.trans inf_le_left) ?_)
    (hx.bundle_post.cap_nonneg ..)
  intro v r vl vu
  have a := hy.neutral.le_deg_inf r hy.reg
  rw [hy.eq] at a
  have b := (r.inf hy.reg).le_cap (inf_le_inf vu (le_refl y)) t
  linarith only [a,b,e,mul_le_mul_of_nonneg_left
    (len_mono (le_inf vl (l.trans inf_le_right))) ht]

variable [W.TiltCompat] [TensorPressureTheory]

/-- In a two-rectangle sum, the rectangle with smaller left factor
has zero capacity even after projecting by the clear right slot.
Therefore it does not increase capacity over the other rectangle. -/
lemma cap_two (hu : W.Host A u) (hv : W.Host B v) (hx : W.Host A x) (l : x ≤ u)
    (hy : W.Clear B y)
    (h : z ≤ x*v ⊔ u*(v ⊓ y)) {t}
    (low : W.cap A x t ≤ 0) :
    W.cap (A*B) z t ≤ W.cap (A*B) (u * (v ⊓ y)) t := by
  let f := (W.η.ob A).id * (W.η.ob B).proj y
  have i := (W.integral_id hu.bundle).mul hy.reg.integral_proj
  have k : f.ker = (W.η.ob A).full * y := by rw [ker_id_mul, Ob.ker_proj hy.le]
  have kz : z ⊓ f.ker ≤ u * (v ⊓ y) := by
    refine (inf_le_inf (h.trans (sup_le (mul_le_mul' l le_rfl)
      (mul_le_mul' le_rfl inf_le_left))) le_rfl).trans ?_
    rw [k, mul_inf_mul_cut hu.le le_rfl hv.le hy.le, inf_eq_left.mpr hu.le]
  have z' : z ≤ x*v ⊔ f.ker := by
    rw [k]
    exact h.trans (sup_le_sup le_rfl (mul_le_mul' hu.le inf_le_right))
  have im : f.map z ≤ x * (W.η.ob (W.post B y)).full := by
    refine (f.map_mono z').trans ?_
    rw [Arr.map_sup, map_ker, sup_bot_eq, map_id_mul hx.le (by rw [Ob.src_proj]; exact hv.le),
      hy.reg.eta_post]
    exact mul_le_mul' le_rfl ((Arr.map_le_full ..).trans (by rw [Ob.tgt_proj]))
  have lim := i.right.cap_mono im t
  have e := hy.neutral_post.clear_full
  rw [e.toHost.cap_swap hx, e.cap_mul hx] at lim
  exact (i.cap_le z t).trans ((add_le_of_nonpos_right
    (lim.trans (mul_nonpos_of_nonneg_of_nonpos (Cut.len_nonneg _) low))).trans
      (i.left.cap_mono kz t))

lemma three_drop (hu : W.Reg A u) (hv : W.Host B v)
    (hx : W.Clear A x) (hy : W.Clear B y)
    (h : z ≤ u*v) (r : z ≤ (W.η.ob A).cross (W.η.ob B) x y) {t} (ht : 0 ≤ t) :
    t * (W.cap (A*B) z t - W.cap (A*B) (z ⊓ x * (W.η.ob B).full) t) ≤
      (W.cap A u t - W.cap A (u ⊓ x) t) * W.cap B (v ⊓ y) t := by
  -- Quotient the first factor by the optimizer, leaving capacity of
  -- the x-restricted image zero. The second projection in cap_two
  -- then provides the bound.
  obtain ⟨o,ro,l,e⟩ := hu.bundle.exists_cap (u ⊓ x) t
  let f := (W.η.ob A).proj o
  let M := (W.outMap A B o).map z
  have hM : M ≤ f.map (u ⊓ x)*v ⊔ f.map u*(v ⊓ y) := by
    refine ((W.outMap A B o).map_mono (le_inf h r)).trans ?_
    rw [mul_inf_cross hu.le hx.le hv.le hy.le, Arr.map_sup,
      W.outMap_rect o (inf_le_left.trans hu.le) hv.le,
      W.outMap_rect o hu.le (inf_le_left.trans hv.le)]
  have rj := hu.inf hx.reg
  have low := ro.cap_image rj l t
  rw [e, sub_self] at low
  have ri := ro.integral_proj.reg_map hu
  calc
    _ ≤ t * W.cap (W.post A o * B) M t := by
      apply mul_le_mul_of_nonneg_left _ ht
      refine le_trans (sub_le_sub_left ?_ _) (ro.out_drop hv.bundle z t)
      exact (hu.bundle.mul hv.bundle).cap_mono
        (inf_le_inf le_rfl (mul_le_mul' (l.trans inf_le_right) le_rfl)) t
    _ ≤ t * W.cap (W.post A o * B) (f.map u * (v ⊓ y)) t := by
      apply mul_le_mul_of_nonneg_left _ ht
      exact cap_two ri.toHost hv (ro.integral_proj.reg_map rj).toHost
        (f.map_mono inf_le_left) hy hM low
    _ ≤ W.cap (W.post A o) (f.map u) t * W.cap B (v ⊓ y) t :=
      ri.cap_mul_ratio ⟨hv.bundle, inf_le_left.trans hv.le⟩
        (ro.cap_image_zero hu hx l ht e) (hy.neutral.cap_zero _) ht
    _ ≤ _ := by
      rw [← e]
      exact mul_le_mul_of_nonneg_right
        (ro.cap_image hu (l.trans inf_le_left) t) (hv.bundle.cap_nonneg ..)

end Conjectures.Bsd.SeedC03.Coh

namespace Conjectures.Bsd.SpineP677.C09.Raw
theorem optimizer_core : SeedC03.C08.CoreTheory :=
  SeedC03.C08.CoreTasks.coreTheory
    RadcomC08Spine.Rotor.atlas_task
    RadcomC08Spine.Rotor.passage_provider
    SeedC03.Rotor.audit_task
    SeedC03.actionTask
    RadcomC08Spine.Rotor.FusionProof.provide
    RadcomC08Spine.Rotor.KernelProof.provide
    RadcomC08Spine.Rotor.GainProof.provide
    SeedC03.C08.CoreTasks.focus

theorem rectangle_spec {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
    (R : Rotor W G) [R.Law] [HasTapes R] :
    Conjectures.Bsd.RadcomMegaC07C08.RectangleSpec R := by
  have : CoreTheory := Conjectures.Bsd.ClosureC08CoreTheory
  have : SectionTheory := Conjectures.Bsd.ClosureC08SectionTheory
  have : RectangleTheory := Conjectures.Bsd.ClosureC08RectangleTheory
  exact RectangleTheory.spec R
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Project -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Weaver Conjectures.Bsd.SeedC03.Sheet Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

section
namespace Weaver.Link

variable [W.Scaled] [R.Law] [HasTapes R] [S.Basic]
  [TensorPressureTheory]

section



lemma project_iris (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    {p F : ι → Profile G} (hp : ∀ i, (p i).Lsc) (hf : ∀ i, ((q + F) i).Lsc)
    {P Q} (hP : S.regular P) (hQ : S.regular Q) (l : P ≤ Q)
    (rect : ∀ i, (p i).Rect (F i) (Q - P)) (w u t) :
    S.iris (E.aug p) (vaug q P) (vaug w u) t - S.iris (E.aug p) (vaug q Q) (vaug w u) t ≤
      ∫ x, S.iris E (q + F) w (t+x) ∂S.layer u P Q := by
  have := h.ready
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w u⟩
  let c := b.pull (bud ι)
  let j := rootSlot ι
  let T := b.slot j
  let z (M) := b.fieldCut (E.aug p) (vaug q M)
  have rP : W.Reg T.obj (T.ker P) := h.reg _ _ hP
  have rQ : W.Reg T.obj (T.ker Q) := h.reg _ _ hQ
  have qle : T.ker Q ≤ T.ker P := (b.basic j).ker_anti l
  have eq (M) : z M = b.sec (E.aug p) ⊓ T.ker M * c.kernels q := by
    unfold z Cloth.fieldCut
    rw [b.kernels_peel (removesRoot ι), comp_bud_vaug, vaug_root]
  have ker : z P ⊓ T.ker Q * c.full = z Q := by
    rw [eq, eq, inf_assoc, Cut.mul_inf_mul_cut rP.le rQ.le (c.kernels_le q)
      (le_refl c.full),
      inf_eq_right.mpr qle, inf_eq_left.mpr (c.kernels_le q)]
  have small : z P ≤ T.ker P * c.kernels q := by rw [eq]; exact inf_le_right
  have proj : z P ≤ (b.fiber j).cross c.baseOb (T.ker Q) (c.fieldCut E (q+F)) := by
    rw [show T.ker Q = T.ker (P + (Q-P)) by rw [add_tsub_cancel_of_le l]]
    exact b.sec_increment (E := E.aug p) (F := Q-P) (H := F) (Y := z P)
      (rectangle_spec R) h.toNormal (removesRoot ι)
      (fun i => (rect i).rev) P q (b.field_le_sec (E.aug p) _) small
  have el (M) (hM : S.regular M) (i) : (vaug q M i).Lsc := by
    cases i with
    | inl i => exact hq i
    | inr _ => exact Sky.Basic.regular_lsc hM
  unfold z at ker
  rw [show vaug w u = b.width from rfl, ← b.cap_field h (hE.aug hp) (el P hP),
    ← b.cap_field h (hE.aug hp) (el Q hQ), b.obj_peel (removesRoot ι),
    ← ker, h.layer (b.color j) u hP hQ l, show w = c.width from rfl]
  simp_rw [← c.cap_field h hE hf]
  exact rQ.out_layer rP qle ⟨c.neutral.bundle, c.field_le ..⟩
    (small.trans (mul_le_mul' le_rfl (c.kernels_le q))) proj _

lemma project (h : L.Link R S) (i : ι)
      (E F : Edges ι (Profile G))
      (hE : E.All S.regular) (_hF : F.Lsc) (hEF : (E + F).All S.regular)
      (hoff : F.erase i = 0)
      (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
      (hsame : ∀ j, j ≠ i → p' j = p j)
      (hle : p i ≤ p' i)
      (hrect : ∀ j, j ≠ i → (p j).Rect (F i j) (p' i - p i))
      (w) {u : ℝ} (_hW : (p' i).mass < u) :
    S.raw (E.aug p) (vaug w u) - S.raw (E.aug p') (vaug w u) ≤
      ∫ x, S.raw (E + F) (w + atOne i x) ∂S.layer u (p i) (p' i) := by
  have ep : verase p' i = verase p i := funext fun j => hsame j.1 j.2
  have el := S.lsc_of_regular hE
  have fl := S.lsc_of_regular hEF
  have pl (j) : (p j).Lsc := Sky.Basic.regular_lsc (hp j)
  have pl' (j) : (p' j).Lsc := by
    by_cases e : j = i
    · subst j; exact Sky.Basic.regular_lsc hp'
    · rw [hsame j e]; exact pl j
  rw [S.raw_aug_as_iris el pl _ _ i, S.raw_aug_as_iris el pl' _ _ i, ep]
  simp_rw [S.raw_as_iris_add fl, Edges.erase_add, hoff, add_zero]
  exact h.project_iris (el.erase i) (q := E.out i) (p := verase p i) (F := F.out i)
    (fun _ => el _ _) (fun _ => pl _) (fun _ => fl _ _) (hp i) hp' hle
    (fun j => hrect _ j.2) _ _ _

end

end Weaver.Link
end

namespace Weaver.Cloth
variable [L.Ready] (b : L.Cloth (ι ⊕ J))

lemma sec_block_add (E : Edges (ι ⊕ J) (Profile G)) (F : Edges ι (Profile G)) :
    let E' := E + F.block 0 0
    b.sec E' = b.sec E ⊓
      (b.pull (embedLeft ι J)).sec (E'.submatrix (embedLeft ι J)) *
        (b.pull (embedRight ι J)).full := by
  intro E'
  refine le_antisymm (le_inf (b.sec_anti ?_) (b.sec_le_block (dividesSum ..) E')) ?_
  · intro i j
    exact le_add_of_nonneg_right zero_le
  apply b.le_sec.mpr
  refine ⟨inf_le_left.trans (b.sec_le E), ?_⟩
  rintro (i|i) (j|j) h
  · exact inf_le_right.trans
      (((b.le_sec_block (dividesSum ..) E').mp le_rfl).2 i j
        (fun e => h (congrArg Sum.inl e)))
  all_goals
    simp only [E', Edges.add_apply, Edges.block_inl_inr, Edges.block_inr_inl,
      Edges.block_inr_inr, Pi.zero_apply, Edges.zero_apply, star_zero, add_zero]
    exact inf_le_left.trans (b.sec_le_edge E h)

lemma field_shades_block_add [L.Shaded] (E : Edges (ι ⊕ J) (Profile G))
    (F : Edges ι (Profile G)) (q) (p : ι → Profile G) :
    let c := b.pull (embedLeft ι J)
    let d := b.pull (embedRight ι J)
    let E' := E + F.block 0 0
    b.fieldCut E' q ⊓ b.shades (Sum.elim p 0) =
      b.fieldCut E q ⊓ (c.sec (E'.submatrix (embedLeft ι J)) ⊓ c.shades p) * d.full := by
  intro c d E'
  have sh : b.shades (Sum.elim p 0) = c.shades p * d.full := by
    rw [b.shades_split (dividesSum ..)]
    change c.shades p * d.shades 0 = _
    rw [d.shades_zero]
  rw [fieldCut, fieldCut, b.sec_block_add E F, sh,
    Cut.inf_mul_cut (c.sec_le _) (c.shades_le _) (le_refl d.full)]
  rw [inf_right_comm (b.sec E) _ (b.kernels q), inf_assoc]

end Weaver.Cloth


variable [W.Scaled] [R.Law] [HasTapes R] [S.Basic]
  [TensorPressureTheory]

lemma Weaver.Link.internalRaw (h : L.Link R S) : S.InternalRaw := by
  have := h.ready
  have := h.shaded
  intro ι J _ _ E F q hE hF hq w u hu s t _ l E' w'
  choose p hp using fun i => Cells.exists_mass G (hu i)
  let f := embedLeft ι J
  let g := embedRight ι J
  have div : Divides f g := dividesSum ..
  let b : L.Cloth (ι ⊕ J) := ⟨palette _, w⟩
  let c := b.pull f
  let d := b.pull g
  have he' : E'.Lsc := hE.add (hF.block (by simp) (by simp))
  have ql (i) := Sky.Basic.regular_lsc (hq i)
  have w'e : w' = fun i => b.width i - (Sum.elim p 0 i).mass := by
    funext i; cases i <;> simp [w', b, hp]
  rw [w'e, ← b.cap_field_shades h he' ql, ← b.len_field_shades h he',
    show w = b.width from rfl, ← b.cap_field h hE ql, ← b.len_field h hE,
    b.field_shades_block_add E F, b.obj_split div]
  have k := (c.clear_sec (E'.submatrix f)).inf (c.clear_shades p)
  have sm : b.fieldCut E q ≤ c.full * d.fieldCut (E.submatrix g) (q ∘ g) :=
    (b.field_le_split div E q).trans (mul_le_mul' (c.field_le ..) le_rfl)
  refine (k.out_compare ⟨d.neutral.bundle, d.field_le ..⟩ sm l).trans ?_
  rw [add_comm]
  refine add_le_add (le_refl _) ?_
  change _ ≤ budget c.width * S.iris (E.submatrix g) (q ∘ g) d.width s
  have eg : (E.submatrix g).Lsc := fun _ _ => hE _ _
  rw [← d.cap_field (q := q ∘ g) h eg (fun i => ql (g i))]
  exact mul_le_mul_of_nonneg_right (by
    let := Fintype.ofFinite ι; rw [c.r_obj_univ]; exact le_budget _) (d.neutral.bundle.cap_nonneg ..)

end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Low -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Weaver Conjectures.Bsd.SeedC03.Sheet Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

lemma Weaver.Cloth.shades_single (c : L.Cloth Unit) (P) :
    c.shades (fun _ => P) = c.needle true () P :=
  batch_single _ ()

lemma Weaver.Cloth.pair_cross [L.Ready] [L.Shaded] (c : L.Cloth (Unit ⊕ Unit))
    (E : Edges (Unit ⊕ Unit) (Profile G)) {F N}
    (r : (E (.inl ()) (.inr ())).Rect F N) :
    let l := c.pull (embedLeft Unit Unit)
    let d := c.pull (embedRight Unit Unit)
    c.sec E ≤ l.baseOb.cross d.baseOb (l.shades (fun _ => F)) (d.shades (fun _ => N)) := by
  intro l d
  have : IsEmpty {i : Unit ⊕ Unit // i ≠ .inl () ∧ i ≠ .inr ()} :=
    ⟨by rintro ⟨(_|_),hl,hr⟩; exact hl rfl; exact hr rfl⟩
  refine (c.sec_le_edge E (Sum.inl_ne_inr (a := ()) (b := ()))).trans ?_
  rw [edge, full_empty, mul_one, shades_single, shades_single]
  unfold baseOb
  rw [l.obj_single (), d.obj_single ()]
  exact c.diag_rect true (.inl ()) (.inr ()) r

section

variable [W.Scaled] [R.Law] [HasTapes R] [S.Basic]
  [TensorPressureTheory]

lemma Weaver.Link.threeRaw (h : L.Link R S) : S.ThreeRaw := by
  have := h.ready
  have := h.shaded
  intro P Q Q' hP hQ hQ' u v t ht F N _ _ rect
  let E : Edges (Unit ⊕ Unit) (Profile G) := Edges.aug 0 (fun _ => P)
  let q : Unit ⊕ Unit → Profile G := vaug (fun _ => Q) Q'
  let b : L.Cloth (Unit ⊕ Unit) := ⟨palette _, vaug (fun _ => u) v⟩
  let f := embedLeft Unit Unit
  let g := embedRight Unit Unit
  let l := b.pull f
  let d := b.pull g
  have div : Divides f g := dividesSum ..
  have el : E.Lsc := Edges.Lsc.aug (by simp) (fun _ => hP)
  have hq (i) : S.regular (q i) := by cases i; exact hQ; exact hQ'
  have ql (i) : (q i).Lsc := Sky.Basic.regular_lsc (hq i)
  have rl := l.reg_field h (E.submatrix f) (q := q ∘ f) (fun _ => hq _)
  have rd := d.reg_field h (E.submatrix g) (q := q ∘ g) (fun _ => hq _)
  have key := Coh.three_drop rl rd.toHost (l.clear_shades (fun _ => F))
    (d.clear_shades (fun _ => N)) (b.field_le_split div E q)
    ((b.field_le_sec ..).trans (b.pair_cross E rect)) ht.le
  let p : Unit ⊕ Unit → Profile G := vaug (fun _ => F) 0
  have e : b.shades p = l.shades (fun _ => F) * (W.η.ob d.obj).full := by
    rw [b.shades_split div]
    change l.shades _ * d.shades 0 = _
    rw [d.shades_zero]; rfl
  have w : (fun i => b.width i - (p i).mass) = vaug (fun _ => u-F.mass) v := by
    funext i; cases i <;> simp [b,p]
  have ll : (E.submatrix f).Lsc := fun _ _ => el _ _
  have dl : (E.submatrix g).Lsc := fun _ _ => el _ _
  have lq (i) : ((q ∘ f) i).Lsc := ql _
  have dq (i) : ((q ∘ g) i).Lsc := ql _
  rw [show l.obj * d.obj = b.obj from (b.obj_split div).symm,
    ← e, b.cap_field h el ql, b.cap_field_shades h el ql, w,
    l.cap_field h ll lq, l.cap_field_shades h ll lq,
    d.cap_field_shades h dl dq] at key
  exact key

end

namespace TwoSlots
variable {A B : W.C.Ob} {t : ℝ}

def slotExcess (W : Coh) (A : W.C.Ob) (t : ℝ) (x : W.G.Cut) :=
  W.cap A x t - t * len x

lemma over_nonpos (a : W.Neutral A) (ht : 0 ≤ t) (x : W.G.Cut) :
    slotExcess W A t x ≤ 0 :=
  sub_nonpos.mpr (a.cap_le_mul x ht)

lemma over_clear {x : W.G.Cut} (h : W.Clear A x) (ht : 0 ≤ t) :
    slotExcess W A t x = 0 := sub_eq_zero.mpr (h.cap_exact ht)

lemma over_sort (a : W.Neutral A) (t : ℝ) (x y : W.G.Cut) :
    slotExcess W A t x + slotExcess W A t y ≤ slotExcess W A t (x ⊓ y) + slotExcess W A t (x ⊔ y) := by
  unfold slotExcess
  rw [sub_add_sub_comm, ← mul_add, sub_add_sub_comm, ← mul_add, len_val]
  exact sub_le_sub_right (a.bundle.cap_sort x y (le_refl t)) _

lemma over_inf (a : W.Neutral A) (ht : 0 ≤ t) (x y : W.G.Cut) :
    slotExcess W A t x + slotExcess W A t y ≤ slotExcess W A t (x ⊓ y) :=
  (over_sort a t x y).trans (add_le_of_nonpos_right (over_nonpos a ht _))

variable [TensorPressureTheory]

lemma over_mul {x y : W.G.Cut} (h : W.Clear A x) (hy : W.Host B y) (t : ℝ) :
    slotExcess W (A*B) t (x*y) = len x * slotExcess W B t y := by
  rw [slotExcess, h.cap_mul hy, slotExcess, Cut.len_mul h.le hy.le]
  ring

lemma over_cross {x y : W.G.Cut} (h : W.Clear A x) (hy : W.Host B y) (b : W.Neutral B)
    (ht : 0 ≤ t) :
    (W.r A - len x) * slotExcess W B t y ≤
      slotExcess W (A*B) t ((W.η.ob A).cross (W.η.ob B) x y) := by
  have a := h.neutral
  have e := over_sort (a.mul b) t (x * (W.η.ob B).full) ((W.η.ob A).full * y)
  rw [over_clear (h.mul b.clear_full) ht, over_mul a.clear_full hy,
    Cut.mul_inf_mul_cut h.le le_rfl le_rfl hy.le, inf_eq_left.mpr h.le,
    inf_eq_right.mpr hy.le, over_mul h hy, zero_add] at e
  rw [sub_mul]
  exact sub_le_iff_le_add'.mpr e

lemma over_grid (a : W.Neutral A) (b : W.Neutral B) (ht : 0 ≤ t)
    {H z y : W.G.Cut} (ch : W.Clear (A*B) H)
    (ly : y ≤ (W.η.ob B).full)
    (zh : z ≤ H) (ze : H ⊓ (W.η.ob A).full * y ≤ z)
    (c : Cells G) (X : Profile G → W.G.Cut) (cx : ∀ P, W.Clear A (X P))
    (x0 : X 0 = (W.η.ob A).full) (xs : ∀ P Q, X (P ⊔ Q) = X P ⊓ X Q)
    (cost : ∀ P, W.r A - len (X P) ≤ P.mass)
    (end_ : X c.total = ⊥)
    (Y : ℕ → W.G.Cut) (yl : ∀ i, Y i ≤ y)
    (rect : ∀ i, z ≤ (W.η.ob A).cross (W.η.ob B) (X (c.cell i)) (Y i))
    (e : ℝ) (same : ∀ i, slotExcess W B t (Y i) = e) :
    c.total.mass * e ≤ slotExcess W (A*B) t z := by
  have step (s : Finset ℕ) : ∃ D, z ≤ D ∧ D ≤ H ∧
      D ≤ (W.η.ob A).cross (W.η.ob B) (X (s.sup c.cell)) y ∧
      (∑ i ∈ s, (c.cell i).mass) * e ≤ slotExcess W (A*B) t D := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨H, zh, le_rfl, ?_, by rw [over_clear ch ht, Finset.sum_empty, zero_mul]⟩
      rw [Finset.sup_empty, show X ⊥ = _ from x0, Ob.cross_full_left _ ly, ← W.η.ob_mulT]
      exact ch.le
    | @insert i s hi ih =>
      obtain ⟨D, zd, dh, dr, low⟩ := ih
      refine ⟨_ ⊓ D, le_inf (rect i) zd, inf_le_right.trans dh, ?_, ?_⟩
      · rw [Finset.sup_insert, xs, Ob.cross_inf_left (cx _).le (cx _).le ly]
        exact inf_le_inf (Ob.cross_mono _ _ le_rfl (yl i)) dr
      · rw [Finset.sum_insert hi, add_mul]
        refine (add_le_add ?_ low).trans (over_inf (a.mul b) ht _ _)
        rw [← same i]
        exact (mul_le_mul_of_nonpos_right (cost _) (over_nonpos b ht _)).trans
          (over_cross (cx _) ⟨b.bundle,(yl i).trans ly⟩ b ht)
  obtain ⟨D,zd,dh,dr,low⟩ := step c.s
  rw [show X (c.s.sup c.cell) = _ from end_, Ob.cross_bot_left] at dr
  rw [zd.antisymm ((le_inf dh dr).trans ze)]
  rwa [Cells.total, ← c.sum_eq]

end TwoSlots

variable [W.Scaled] [R.Law] [HasTapes R] [S.Basic]
  [TensorPressureTheory]

open TwoSlots

lemma Weaver.Link.doubleRaw (h : L.Link R S) : S.DoubleRaw := by
  have := h.ready
  have := h.shaded
  intro ι _ E p q Q hE hp hq hQ w s t hs ht
  have ql (i) := Sky.Basic.regular_lsc (hq i)
  obtain ⟨c, cost, rect⟩ := Cells.exists_rect p Q hp hQ.below hs
  let F := E.aug fun i => (p i).rev
  let r := vaug q 0
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w s⟩
  let d := b.pull (bud ι)
  let j := rootSlot ι
  let H := b.sec F
  let z := b.fieldCut F r
  let y := d.fieldCut E q
  have hF : F.Lsc := hE.aug (fun i => (hp i).rev)
  have rl : ∀ i, (r i).Lsc := by rintro (i|_); exact ql _; simp [r]
  have zh : z ≤ H := b.field_le_sec ..
  have ze : H ⊓ (b.fiber j).full * y ≤ z := by
    change _ ≤ H ⊓ b.kernels (vaug q 0)
    rw [b.kernels_peel (removesRoot ι), vaug_root, (b.basic j).ker_zero, comp_bud_vaug]
    exact inf_le_inf le_rfl (mul_le_mul' le_rfl (d.field_le_kernels E q))
  have zy : z ≤ (b.fiber j).full * y := by
    refine (b.field_le_peel (removesRoot ι) F r).trans ?_
    rw [show r (rootSlot ι) = 0 by rfl, (b.basic _).ker_zero]
    exact le_rfl
  let X := b.needle true j
  let Y (i) := y ⊓ d.shades (fun k => (Q k).rt (c.z i))
  have cross (i) : z ≤ (b.fiber j).cross d.baseOb (X (c.cell i)) (Y i) := by
    have rr (k) : (F j (bud ι k)).Rect (c.cell i) ((Q k).rt (c.z i)) := by
      simpa only [j,F,Edges.aug_root, Profile.rev_rev] using rect k i
    exact b.sec_rect_aux (E := F) (removesRoot ι) true rr zh (d.field_le E q) zy
  let e := S.surplus E q (w - fun i => (Q i).mass) t
  have same (i) : slotExcess W d.obj t (Y i) = e := by
    unfold slotExcess Y y
    rw [d.cap_field_shades h hE ql, d.len_field_shades h hE]
    simp only [Profile.mass_rt]
    rfl
  have rk : W.r (b.slot j).obj = s := by
    rw [(b.basic j).rank, b.slot_width, b.slot_ρ, one_mul]; exact max_eq_left hs
  have lx (P) : len (X P) = max (s - P.mass) 0 := by
    have e' : len (X P) = 1 * max (max s 0 - P.mass) 0 := (b.basic_needle true j).len_ker P
    rwa [max_eq_left hs, one_mul] at e'
  change s * e ≤ S.surplus F r b.width t
  rw [Sky.surplus, ← b.cap_field h hF rl, ← b.len_field h hF,
    b.obj_peel (removesRoot ι)]
  have clear : W.Clear ((b.slot j).obj * d.obj) H := by
    rw [show (b.slot j).obj * d.obj = b.obj from (b.obj_peel (removesRoot ι)).symm]
    exact b.clear_sec _
  refine (le_of_eq (congrArg (· * e) cost.symm)).trans (over_grid
    (b.basic j).neutral d.neutral ht clear (d.field_le E q)
    zh ze c X (b.clear_shade j)
    (b.needle_zero true j) (b.needle_sup true j) ?_ ?_ Y (fun _ => inf_le_left)
    cross e same)
  · intro P
    rw [lx, rk, sub_le_comm]
    exact le_max_left ..
  · exact (eq_of_len_eq bot_le (by rw [lx, cost]; simp)).symm

end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/CouplingTape -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


namespace Coupling

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.Sheet Filter
open scoped Topology

variable {W : Coh} [W.Core] {G : QGroup}
variable {R : Rotor W G} {T S : Kernel W G}


variable [R.ActionRules] [R.KernelRules]

lemma early_gap (hT : T.Input R) {X : W.G.Cut} (hX : W.Visible T.obj X)
    (P : Profile G) :
    Tendsto (fun z => gap X (T.ker (P.rt z))) Z.early
      (𝓝 (⨆ z, gap X (T.ker (P.rt z)))) := by
  have h := CoreAction.Basic.early (hT.core P).orbit hX
  simp_rw [hT.tr_ker, inf_comm _ X] at h
  have bdd : BddBelow (Set.range (fun z => len (X ⊓ T.ker (P.rt z)))) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => Cut.len_nonneg _⟩
  simp_rw [gap_eq]
  have key (c : ℝ) (f : Z G → ℝ) (hf : BddBelow (Set.range f)) :
      (⨆ z, c - f z) = c - ⨅ z, f z := by
    have hle z := sub_le_sub_left (ciInf_le hf z) c
    apply le_antisymm (ciSup_le hle)
    rw [sub_le_comm]
    exact le_ciInf fun z => sub_le_comm.mp (le_ciSup ⟨_,Set.forall_mem_range.mpr hle⟩ z)
  rw [key _ _ bdd]
  exact h.const_sub _

def tape (hT : T.Input R) (f : W.G.Cut → W.G.Cut)
    (join : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y) :
    Side W.G.Cut G where
  host := (W.η.ob T.obj).full
  cyl := f
  join _ _ _ _ := join _ _
  good := W.Visible T.obj
  on _ h := h.le
  nonneg := Cut.len_nonneg
  K := T.ker
  zero := hT.toBasic.ker_zero
  inter := hT.ker_sup
  cost := ⟨T.ρ, fun P Q _ => by
    refine le_trans ?_ (hT.toBasic.dist_ker_le P Q)
    rw [Cut.dist_eq, d1_eq]
    exact le_add_of_nonneg_right (gap_nonneg ..)⟩
  good_inf _ h P := (show W.Visible _ _ from h).inf (hT.visible P)
  generic _ h P := early_gap hT h P

def tapeLeft (hT : T.Input R) (S : Kernel W G) : Side W.G.Cut G :=
  tape hT (· * (W.η.ob S.obj).full) (fun _ _ => Cut.sup_mul_cut ..)

def tapeRight (T : Kernel W G) (hS : S.Input R) : Side W.G.Cut G :=
  tape hS ((W.η.ob T.obj).full * ·) (fun _ _ => Cut.mul_sup_cut ..)

lemma tape_coupled (hR : Conjectures.Bsd.RadcomMegaC07C08.RectangleSpec R) (hT : T.Input R) (hS : S.Input R)
    {P : Profile G} (hP : P.Lsc) :
    Coupled ((tapeLeft hT S).flank P.rev) ((tapeRight T hS).flank P) (T.diag S P) := by
  apply Side.coupled _ _ _ hP
  · intro X X' Y hle hr
    have h := hR.increment hT hS hr X 0
    rw [hS.toBasic.ker_zero, zero_add, add_tsub_cancel_of_le hle] at h
    exact h
  · intro X X' Y hle hr
    have h := hR.increment hT hS hr.rev 0 X
    rw [Profile.rev_rev, hT.toBasic.ker_zero, zero_add, add_tsub_cancel_of_le hle] at h
    rw [sup_comm]; exact h
  · intro X Y Z U hx hy hz hu
    change gap ((X * (W.η.ob S.obj).full) ⊓ ((W.η.ob T.obj).full * Y)) _ = _
    change X ≤ (W.η.ob T.obj).full at hx
    change Y ≤ (W.η.ob S.obj).full at hy
    rw [Cut.mul_inf_mul_cut hx le_rfl le_rfl hy, inf_eq_left.mpr hx, inf_eq_right.mpr hy]
    exact gap_mul_cross hx hz hy hu

/-- An exhaustion budget for additional slots of total mass `c`. -/
def Exhausts (T : Kernel W G) (X : W.G.Cut) (c : ℝ) : Prop :=
  ∃ (U : W.G.Cut) (F : Profile G), X ≤ U ⊓ T.ker F ∧
    ∀ P : Profile G, F.mass + c ≤ P.mass → len (U ⊓ T.ker P) ≤ 0

omit [W.Core] in
lemma exhausts_slot (hT : T.Basic) (F : Profile G) (c : ℝ)
    (h : T.width ≤ F.mass + c) : Exhausts T (T.ker F) c :=
  ⟨_, F, le_inf (hT.visible F).le le_rfl, fun P hp => by
    refine (len_mono inf_le_right).trans ?_
    rw [hT.len_ker, max_eq_right (sub_nonpos.mpr (h.trans hp)), mul_zero]⟩

lemma tangents_cap {A : W.C.Ob} (a : W.Bundle A) (X : W.G.Cut) :
    Tangents (W.cap A X) (len ∘ W.capHi A X) where
  continuous := a.continuous_cap X
  lower _ := a.cap_tangent X _ _
  upper {s t} _ := by
    simp only [Function.comp_apply]
    linarith only [a.cap_tangent X t s]

lemma coupling_loss [TensorPressureTheory] (hR : Conjectures.Bsd.RadcomMegaC07C08.RectangleSpec R)
    (hT : T.Input R) (hS : S.Input R) {P : Profile G} (hP : P.Lsc)
    {X Y : W.G.Cut} (x : W.Reg T.obj X) (y : W.Reg S.obj Y)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ex : Exhausts T X (m * P.comass)) (ey : Exhausts S Y (n * P.mass))
    {t : ℝ} (ht : 0 ≤ t) :
    ((n:ℝ)+m-1)/(n*m) * W.cap (T.obj*S.obj) (X*Y) t ≤
      W.cap (T.obj*S.obj) (X*Y) t - W.cap (T.obj*S.obj) (X*Y ⊓ T.diag S P) t := by
  have a := x.bundle
  have b := y.bundle
  have z := hT.neutral.mul hS.neutral
  have ab := z.bundle
  rw [add_comm (n:ℝ), mul_comm (n:ℝ)]
  refine (tape_coupled hR hT hS hP).capacity hm hn
    (W.capHi _ X) (W.capHi _ Y) _ _ (W.cap _ Y) _ _
    _ (x.upper_pre (hT.neutral.cap_zero X))
    (fun t => (a.reg_capHi X t).visible) (fun t => (b.reg_capHi Y t).visible)
    ?_ ?_ ?_ ?_ (x.len_capHi) (x.cap_mul_left y.toHost)
    (b.monotone_cap Y) (b.cap_nonneg Y) (hS.neutral.cap_zero Y)
    (z.cap_zero _) (z.cap_zero _)
    (tangents_cap b Y) (tangents_cap ab _) (tangents_cap ab _) ht
  · obtain ⟨U,F,l,e⟩ := ex
    rw [← P.mass_rev] at e
    intro f
    exact Side.budget _ _ U _ e _ _ F (fun i => (a.capHi_le X (f i)).trans l) le_rfl
  · obtain ⟨U,F,l,e⟩ := ey
    intro f
    exact Side.budget _ _ U _ e _ _ F (fun i => (b.capHi_le Y (f i)).trans l) le_rfl
  · intro s t
    change (W.capHi _ X s * (W.η.ob S.obj).full) ⊓
      ((W.η.ob T.obj).full * W.capHi _ Y t) ≤ _
    have ax := (a.reg_capHi X s).le
    have by' := (b.reg_capHi Y t).le
    rw [Cut.mul_inf_mul_cut ax le_rfl le_rfl by',
      inf_eq_left.mpr ax, inf_eq_right.mpr by']
    exact x.capHi_mul y s t
  · intro t
    exact le_inf (ab.capHi_mono inf_le_left t) ((ab.capHi_le _ t).trans inf_le_right)

end Coupling
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/ProbeCouple -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Weaver Conjectures.Bsd.SeedC03.Sheet Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

namespace Weaver.Cloth
variable (c : L.Cloth ι)

def spindle (i : ι) : Kernel W G := (c.slot i).amplify (c.erase i).obj

lemma obj_peel' {i} (d : Removes i f) :
    c.obj = (c.pull f).obj * (c.slot i).obj := by
  rw [c.obj_peel d]
  exact (c.apart_peel d).commute.eq

lemma spindle_obj (i) : (c.spindle i).obj = c.obj :=
  (c.obj_peel' (removesSubtype i)).symm

lemma spindle_input [R.KernelRules] [L.Ready] (h : L.Normal R)
    (hpos : 0 < W.r c.obj) (i) : (c.spindle i).Input R := by
  apply Kernel.Input.amplify (h.normal _ _).toInput (c.erase i).neutral
  rw [c.obj_peel (removesSubtype i), W.r_mul] at hpos
  exact pos_of_mul_pos_right hpos (W.r_nonneg _)

lemma spindle_ker [L.Ready] (i P) : (c.spindle i).ker P = c.kAt false i P :=
  ((c.aparte_peel (removesSubtype i)).commute_cut ((c.basic i).ker_le P) le_rfl).eq.symm

omit [Finite ι] in
lemma aparte_peel' {i} (d : Removes i f) (j) :
    (c.fiber i).Apart ((c.pull f).erase j).baseOb := by
  rw [base_batch]
  exact Ob.apart_ten fun k _ => c.aparte (d.ne k.val).symm

lemma edge_spindle [L.Ready] {i} (d : Removes i f) (j P) :
    c.edge (f j) i P = ((c.pull f).spindle j).diag (c.slot i) P := by
  rw [c.edge_swap (d.ne j), c.edge_peel d, slot_pull, ← c.diag_swap (d.ne j),
    spindle, slot_pull]
  have amp : ((c.slot (f j)).amplify ((c.pull f).erase j).obj).diag (c.slot i) P =
      ((c.pull f).erase j).full * (c.slot (f j)).diag (c.slot i) P :=
    (c.algebra (f j) i).amplify _ P
  rw [amp]
  have ha : (c.fiber (f j)).Apart ((c.pull f).erase j).baseOb :=
    (c.pull f).aparte_peel (removesSubtype j)
  exact ((ha.mul_left (c.aparte_peel' d j)).commute_cut (c.diag_le ..) le_rfl).eq

lemma spindle_exhaust [S.Basic] (h : L.Link R S) (hE : E.Lsc)
    (p : ι → Profile G) (y : ι) (u : ℝ) (hu : c.width y - E.cost y - (p y).mass ≤ u) :
    Coupling.Exhausts (c.spindle y) (c.fieldCut E p) u := by
  have := h.ready
  refine ⟨c.sec E, p y, le_inf (c.field_le_sec ..) ?_, ?_⟩
  · rw [c.spindle_ker]
    exact (c.field_le_kernels ..).trans (c.kAll_le_kAt false p y)
  intro P hp
  rw [c.spindle_ker, ← c.kernels_atOne, ← fieldCut,
    c.len_field h hE, Sky.irisLen, Sky.raw, S.vol_vanish hE (i := y)]
  simp only [Pi.sub_apply, atOne_self]
  linarith only [hp, hu]

lemma field_aug_zero [L.Ready] (b : L.Cloth (ι ⊕ Unit))
    (E : Edges ι (Profile G)) (p P) :
    b.fieldCut (E.aug 0) (vaug p P) =
      (b.pull (bud ι)).fieldCut E p * (b.slot (rootSlot ι)).ker P := by
  rw [b.field_eq_peel (removesRoot ι) (by simp), comp_bud_vaug, vaug_root,
    Edges.submatrix_bud]
  exact ((b.aparte_peel (removesRoot ι)).commute_cut ((b.basic _).ker_le _) (field_le ..)).eq

lemma field_aug_le [L.Ready] (b : L.Cloth (ι ⊕ Unit))
    (E : Edges ι (Profile G)) (p P) (y : ι) (F) :
    b.fieldCut (E.aug (atOne y F)) (vaug p P) ≤
      b.fieldCut (E.aug 0) (vaug p P) ⊓
      ((b.pull (bud ι)).spindle y).diag (b.slot (rootSlot ι)) F := by
  refine le_inf (inf_le_inf (b.sec_anti ?_) le_rfl) ?_
  · rintro (i|_) (j|_) <;> simp
  · have e := b.sec_le_edge (E.aug (atOne y F)) ((removesRoot ι).ne y)
    change _ ≤ b.edge _ _ (atOne y F y) at e
    rw [atOne_self, b.edge_spindle (removesRoot ι)] at e
    exact (b.field_le_sec ..).trans e

end Weaver.Cloth

variable [W.Scaled] [R.Law] [HasTapes R] [S.Basic]
  [TensorPressureTheory]

namespace Weaver.Link

lemma couple_iris (h : L.Link R S) (hE : E.Lsc) (y : ι) (hq : ∀ i, S.regular (q i))
    (w : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    {P} (hP : S.regular P) {u : ℝ} (hu : 0 ≤ u)
    {F : Profile G} (hF : F.Lsc) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb : u - P.mass ≤ n * F.mass)
    (hc : w y - E.cost y - (q y).mass ≤ m * F.comass) :
    let U := S.iris (E.aug 0) (vaug q P) (vaug w u) t
    ((n:ℝ)+m-1)/(n*m) * U ≤
      U - S.iris (E.aug (atOne y F)) (vaug q P) (vaug w u) t := by
  have := h.ready
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w u⟩
  let c := b.pull (bud ι)
  let T := b.slot (rootSlot ι)
  have hl (j) : (vaug q P j).Lsc := by
    apply Sky.Basic.regular_lsc (S := S)
    cases j with
    | inl j => exact hq j
    | inr _ => exact hP
  have h₀ : (E.aug 0).Lsc := hE.aug (by simp)
  have h₁ : (E.aug (atOne y F)).Lsc :=
    hE.aug fun i => by by_cases e : i = y <;> simp [e,hF]
  dsimp only
  rw [show vaug w u = b.width from rfl, ← b.cap_field h h₀ hl, ← b.cap_field h h₁ hl]
  by_cases hp : 0 < W.r c.obj
  · refine le_trans ?_ (sub_le_sub_left (b.neutral.bundle.cap_mono
      (b.field_aug_le E q P y F) t) _)
    rw [b.field_aug_zero, b.obj_peel' (removesRoot ι), ← c.spindle_obj y]
    have hT : T.Input R := (h.normal _ _).toInput
    have uT : T.width = u := max_eq_left hu
    have : R.KernelRules := optimizer_core.kernel R
    have : R.ActionRules := optimizer_core.action R
    exact Coupling.coupling_loss (rectangle_spec R) (c.spindle_input h.toNormal hp y)
      hT hF (by rw [c.spindle_obj]; exact c.reg_field h E hq) (h.reg _ _ hP) hn hm
      (c.spindle_exhaust h hE q y _ hc)
      (Coupling.exhausts_slot hT.toBasic _ _ (by rw [uT]; linarith only [hb])) ht
  · have bz : W.r b.obj = 0 := by
      rw [b.obj_peel' (removesRoot ι), W.r_mul,
        show W.r c.obj = 0 from le_antisymm (not_lt.mp hp) (W.r_nonneg _), zero_mul]
    have e (E' : Edges _ (Profile G)) : W.cap b.obj (b.fieldCut E' (vaug q P)) t = 0 := by
      refine le_antisymm ?_ (b.neutral.bundle.cap_nonneg ..)
      refine (b.neutral.bundle.cap_mono (b.field_le ..) t).trans ?_
      simpa [b.len_full,bz] using b.neutral.cap_le_mul b.full ht
    rw [e,e,mul_zero,sub_self]

lemma couple (h : L.Link R S) {E : Edges ι (Profile G)} (hE : E.All S.regular)
      {x y : ι} (hne : x ≠ y) {w : ι → ℝ} (hw : 0 ≤ w x)
      {P} (hP : S.regular P) {u : ℝ} (hW : P.mass < u)
      {F : Profile G} (hF : F.Lsc) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (hb : u - P.mass ≤ n * F.mass) (hc : w y - E.cost y ≤ m * F.comass) :
    let U := S.raw (E.aug (atOne x P)) (vaug w u)
    ((n:ℝ)+m-1)/(n*m) * U ≤
      U - S.raw (E.aug (atOne x P + atOne y F)) (vaug w u) := by
  have el := S.lsc_of_regular hE
  have pl : ∀ i, (atOne x P i).Lsc :=
    fun i => Sky.Basic.regular_lsc (S.regular_atOne x hP i)
  have ql : ∀ i, ((atOne x P + atOne y F) i).Lsc :=
    fun i => (pl i).add (by by_cases e : i = y <;> simp [e,hF])
  let j : {i // i ≠ x} := ⟨y,hne.symm⟩
  have e : verase (atOne y F) x = atOne j F := by
    funext k
    by_cases h : k = j
    · subst k; rw [atOne_self]; exact atOne_self ..
    · rw [atOne_other h]
      exact atOne_other (show k.val ≠ y from fun e => h (Subtype.ext e)) F
  dsimp only
  rw [S.raw_aug_as_iris el pl _ _ x, S.raw_aug_as_iris el ql _ _ x,
    verase_add, verase_atOne, e, zero_add, Pi.add_apply, atOne_other hne, add_zero, atOne_self]
  refine h.couple_iris (el.erase x) j (fun _ => hE _ _) _ hw hP
    (P.mass_nonneg.trans hW.le) hF hn hm hb ?_
  rwa [Edges.cost_erase, sub_sub, sub_add_cancel]

omit [S.Basic] [TensorPressureTheory] in
lemma jensen_iris (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    (w : ι → ℝ) {P} (pl : P.Lsc) (hP : S.regular P)
    {u : ℝ} (hW : P.mass < u) (s : ℝ) :
    let t := u - P.mass
    t * S.iris E q w (s + -(S.price u P / t)) ≤
      S.iris (E.aug 0) (vaug q P) (vaug w u) s := by
  have := h.ready
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w u⟩
  let c := b.pull (bud ι)
  let T := b.slot (rootSlot ι)
  have hT := b.basic (rootSlot ι)
  have el : (E.aug 0).Lsc := hE.aug (by simp)
  have ql : ∀ i, (vaug q P i).Lsc := by rintro (i|_); exact hq _; exact pl
  intro t
  have ht : 0 < t := sub_pos.mpr hW
  have hw : T.width = u := max_eq_left (P.mass_nonneg.trans hW.le)
  have he : len (T.ker P) = t := by
    rw [hT.len_ker, hw, max_eq_left ht.le, b.slot_ρ, one_mul]
  have r : W.Reg T.obj (T.ker P) := h.reg _ _ hP
  have p : S.price u P = -W.deg T.obj (T.ker P) := h.price _ _ hP
  rw [show vaug w u = b.width from rfl, ← b.cap_field h el ql, show w = c.width from rfl,
    ← c.cap_field h hE hq,
    b.field_aug_zero, b.obj_peel' (removesRoot ι)]
  nth_rw 1 [← he]
  apply r.mul_cap_le_right ⟨c.neutral.bundle, c.field_le E q⟩
  rw [add_sub_cancel_left, he, neg_mul, div_mul_cancel₀ _ ht.ne', p, neg_neg]

omit [TensorPressureTheory] in
lemma jensen (h : L.Link R S) {E : Edges ι (Profile G)} (hE : E.All S.regular)
      (x : ι) (w : ι → ℝ) {P} (hP : S.regular P) {u : ℝ} (hW : P.mass < u) :
    let t := u - P.mass
    t * S.raw E (w - atOne x (S.price u P / t)) ≤
      S.raw (E.aug (atOne x P)) (vaug w u) := by
  have el := S.lsc_of_regular hE
  have pl : ∀ i, (atOne x P i).Lsc :=
    fun i => Sky.Basic.regular_lsc (S.regular_atOne x hP i)
  intro t
  rw [sub_eq_add_neg w, ← atOne_neg, S.raw_as_iris_add el,
    S.raw_aug_as_iris el pl _ _ x, verase_atOne, atOne_self]
  exact h.jensen_iris (el.erase x) (fun _ => el _ _) _ (Sky.Basic.regular_lsc hP) hP hW _

end Weaver.Link
end Conjectures.Bsd.SpineP677.C09.Raw

namespace Conjectures.Bsd.SpineP677.C09.Raw

theorem lawServiceProof : Sky.LawService where
  proveLaws {W} _ _ _ _ _ _ _ _ {S} _ h := by
    have : TensorPressureTheory := Conjectures.Bsd.SeedC03.tensorPressureTheory
    have := h.shrinkLaw
    have := h.zip
    have : S.Wing := {
      project := h.project
      jensen := h.jensen
      couple := h.couple
      focus := h.focus
    }
    exact S.laws_raw h.twoRaw h.splitRaw h.doubleRaw h.threeRaw h.internalRaw

end Conjectures.Bsd.SpineP677.C09.Raw

namespace Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {ι : Type*} {C : Sheet} [C.Tensor] [C.Rectangle] {f : ι → C.Arr}
  {U : ι → C.Cut} {l : List ι} {s : Finset ι}
theorem Cut.list_ten_le_full {X : ι → C.Ob} (h : ∀ i ∈ l, U i ≤ (X i).full) :
    l.ten U ≤ (l.ten X).full := by
  induction l with
  | nil => rw [List.ten_nil, List.ten_nil, full_one]
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons]
    exact mul_le_full h.1 (ih h.2)

lemma Arr.map_list_ten (h : ∀ i ∈ l, U i ≤ (f i).src.full) :
    (l.ten f).map (l.ten U) = l.ten (fun i => (f i).map (U i)) := by
  induction l with
  | nil => rw [List.ten_nil, List.ten_nil, List.ten_nil, ← id_one, Ob.map_id, full_one, inf_idem]
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.ten_cons, List.ten_cons, List.ten_cons, map_mul_cut h.1, ih h.2]
    rw [src_list_ten]
    exact list_ten_le_full h.2

lemma Arr.map_ten (h : ∀ i ∈ s, U i ≤ (f i).src.full) :
    (s.ten f).map (s.ten U) = s.ten (fun i => (f i).map (U i)) :=
  map_list_ten (l := s.toList) (fun _ hi => h _ (Finset.mem_toList.mp hi))

end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet Slice
variable {W : Coh} {s : W.C.Slice} {A B : W.C.Ob} {X Y : W.G.Cut}

namespace Sat
variable (h : W.Sat s)
include h

theorem cell_iso_pull (x : W.Reg s.obj X) (y : W.Reg s.obj Y) (l : X ≤ Y) :
    ∃ g, Arr.On g (W.cell s.obj X Y)
        (W.cell s.host ((W.η.slice s).pull X) ((W.η.slice s).pull Y)) ∧ g.Iso := by
  have t := x.slice y l
  obtain ⟨g,o,i⟩ := (h.thenDo t rfl).over_slice
  have e := (h.valid.flatten t.valid rfl).map W.η
  rw [e.lo,e.hi,x.eta_lo_slice y l,x.eta_hi_slice y l] at o
  exact ⟨g, o.obj, i⟩

end Sat

theorem Reg.cell_iso_mono (x : W.Reg A X) (y : W.Reg A Y) (l : X ≤ Y)
    {i : W.C.Arr} (hi : Arr.On i A B) (m : i.Mono) (c : W.Saturated B i.im)
    (b : W.Bundle B) :
    ∃ g, Arr.On g (W.cell A X Y) (W.cell B ((W.η.arr i).map X) ((W.η.arr i).map Y)) ∧
      g.Iso := by
  have hs : W.Sat ⟨B,A,A,i,A.id⟩ := ⟨⟨hi,⟨rfl,rfl⟩,m,A.epi_id⟩,b,x.bundle,c⟩
  have h := hs.cell_iso_pull x y l
  change ∃ g, Arr.On g (W.cell A X Y) (W.cell B
    ((W.η.arr i).map ((W.η.arr A.id).comap X))
    ((W.η.arr i).map ((W.η.arr A.id).comap Y))) ∧ g.Iso at h
  rwa [Sheet.Map.arr_id, Ob.comap_id, Ob.comap_id, inf_eq_left.mpr x.le,
    inf_eq_left.mpr y.le] at h
  exact W.η.dom_all A

end Conjectures.Bsd.SeedC03.Coh

/- C09/Cloth/Recolor -/
namespace Conjectures.Bsd.SpineP677.C09.Raw

namespace Weaver
open Conjectures.Bsd.SeedC03.Sheet Ob Arr Cut Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}



section Retag
variable (L) (r s t w : ℝ)

/-- Canonical retagging. -/
def retag (r s w : ℝ) : W.C.Arr :=
  Arr.comp ((L.spool w).enter s) ((L.spool w).enter r).inv

theorem retag_on : Arr.On (L.retag r s w) ((L.tape r w).obj) ((L.tape s w).obj) := by
  change Arr.On (_) ((L.spool w).tag r) ((L.spool w).tag s)
  unfold retag
  constructor <;> simp

theorem iso_retag : (L.retag r s w).Iso :=
  (iso_enter ..).comp (iso_enter ..).inv (by simp)

theorem retag_self : L.retag r r w = (L.tape r w).obj.id := by
  rw [retag, (iso_enter ..).comp_inv, tgt_enter]; rfl

theorem retag_enter : Arr.comp (L.retag r s w) ((L.spool w).enter r) = (L.spool w).enter s := by
  rw [retag, comp_assoc, (iso_enter ..).inv_comp, src_enter, comp_id]; simp

theorem retag_comp : Arr.comp (L.retag s t w) (L.retag r s w) = L.retag r t w := by
  rw [show L.retag r s w = _ from retag.eq_def L r s w, ← comp_assoc, retag_enter]; rfl

/-- Retagging on generic fiber. -/
def retagG (r s w : ℝ) : W.G.Arr :=
  W.η.arr (L.retag r s w)

theorem retagG_on : Arr.On (L.retagG r s w) (W.η.ob (L.tape r w).obj) (W.η.ob (L.tape s w).obj) :=
  W.η.arr_on (L.retag_on ..)

theorem iso_retagG : (L.retagG r s w).Iso :=
  W.η.iso_arrT (L.iso_retag ..)

theorem retagG_enter : Arr.comp (L.retagG r s w) ((W.η.ob (L.spool w)).enter r) =
    (W.η.ob (L.spool w)).enter s := by
  rw [retagG, ← W.η.arr_enterT, ← W.η.arr_compT, retag_enter, W.η.arr_enterT]
  exact (tgt_enter ..).trans (L.retag_on r s w).src.symm

theorem retagG_mask (l h) :
    (L.retagG r s w).map (L.mask r w l h) = L.mask s w l h := by
  rw [mask, ← Arr.map_comp, retagG_enter]; rfl

theorem retagG_ker (P) :
    (L.retagG r s w).map ((L.tape r w).ker P) = (L.tape s w).ker P := by
  change (L.retagG r s w).map (((W.η.ob (L.spool w)).enter r).map (L.ker w P)) = _
  rw [← Arr.map_comp, retagG_enter]; rfl

theorem retagG_shade (P) :
    (L.retagG r s w).map ((L.shade r w).ker P) = (L.shade s w).ker P := by
  change (L.retagG r s w).map (((W.η.ob (L.spool w)).enter r).map (L.second w P)) = _
  rw [← Arr.map_comp, retagG_enter]; rfl

theorem retagG_diag [L.Ready] (r' s' w') (P) :
    (L.retagG r s w * L.retagG r' s' w').map ((L.tape r w).diag (L.tape r' w') P) =
      (L.tape s w).diag (L.tape s' w') P :=
  (Ready.algebra ..).map_iso (Ready.basic ..) (Ready.basic ..)
    (L.retagG_on ..) (L.iso_retagG ..) (L.retagG_ker _ _ _)
    (L.retagG_on ..) (L.iso_retagG ..) (L.retagG_ker _ _ _) P

end Retag

namespace Cloth
variable (c : L.Cloth ι) (d : ι ↪ ℝ)

omit [W.Strict] in
@[simp] theorem recolor_width : (c.recolor d).width = c.width := rfl
omit [W.Strict] in
@[simp] theorem recolor_color : (c.recolor d).color = d := rfl
omit [W.Strict] in
theorem recolor_pull (f : J ↪ ι) :
    (c.recolor d).pull f = (c.pull f).recolor (f.trans d) := rfl

/-- Change color in one slot. -/
def dye (i : ι) : W.C.Arr := L.retag (c.color i) (d i) (c.width i)
def dyeG (i : ι) : W.G.Arr := W.η.arr (c.dye d i)

theorem dye_on (i) : Arr.On (c.dye d i) ((c.slot i).obj) (((c.recolor d).slot i).obj) :=
  L.retag_on ..

theorem iso_dye (i) : (c.dye d i).Iso := L.iso_retag ..

theorem dyeG_on (i) : Arr.On (c.dyeG d i) (c.fiber i) ((c.recolor d).fiber i) :=
  W.η.arr_on (c.dye_on ..)

theorem iso_dyeG (i) : (c.dyeG d i).Iso := W.η.iso_arrT (c.iso_dye ..)

theorem pairwise_dye : Pairwise (Commute on c.dye d) := by
  intro i j hij
  apply commute_of_apart
  · rw [(c.dye_on d i).src, (c.dye_on d j).src]
    exact c.apart hij
  · rw [(c.dye_on d i).tgt, (c.dye_on d j).tgt]
    exact (c.recolor d).apart hij

theorem dyeG_mask (i l h) :
    (c.dyeG d i).map (c.mask i l h) = (c.recolor d).mask i l h :=
  L.retagG_mask ..

theorem dyeG_needle (b i P) :
    (c.dyeG d i).map (c.needle b i P) = (c.recolor d).needle b i P := by
  cases b
  · exact L.retagG_ker ..
  · exact L.retagG_shade ..

theorem dyeG_diag [L.Ready] (i j P) :
    (c.dyeG d i * c.dyeG d j).map ((c.slot i).diag (c.slot j) P) =
      ((c.recolor d).slot i).diag ((c.recolor d).slot j) P :=
  L.retagG_diag ..

variable [Finite ι]

/-- Recolor the product. -/
def paint : W.C.Arr := batch (c.dye d)
def paintG : W.G.Arr := W.η.arr (c.paint d)

theorem paint_on : Arr.On (c.paint d) (c.obj) ((c.recolor d).obj) := by
  constructor
  · rw [paint,batch,src_ten]
    exact Finset.ten_congr' (fun i _ => (c.dye_on d i).src)
  · rw [paint,batch,tgt_ten]
    exact Finset.ten_congr' (fun i _ => (c.dye_on d i).tgt)

theorem iso_paint : (c.paint d).Iso :=
  iso_ten fun i _ => c.iso_dye d i

theorem paint_self : c.paint c.color = c.obj.id := by
  rw [obj, batch, id_ten]
  exact Finset.ten_congr' (fun i _ => L.retag_self ..)

theorem paint_comp (e : ι ↪ ℝ) : Arr.comp ((c.recolor d).paint e) (c.paint d) = c.paint e := by
  rw [paint, batch, paint, batch, ten_comp_ten]
  · exact Finset.ten_congr' (fun i _ => L.retag_comp ..)
  · exact fun i _ => (c.dye_on d i).tgt.trans ((c.recolor d).dye_on e i).src.symm

theorem paint_reindex [Finite J] (h : Function.Surjective f) :
    c.paint d = (c.pull f).paint (f.trans d) :=
  batch_reindex (c.pairwise_dye d) h

theorem paint_split [Finite J] [Finite K] (e : Divides f g) :
    c.paint d = (c.pull f).paint (f.trans d) * (c.pull g).paint (g.trans d) :=
  batch_split (c.pairwise_dye d) e

theorem paint_peel [Finite J] {i} (e : Removes i f) :
    c.paint d = c.dye d i * (c.pull f).paint (f.trans d) :=
  batch_peel (c.pairwise_dye d) e

theorem paint_pair {i j} (h : i ≠ j) :
    c.paint d = c.dye d i * c.dye d j *
      (c.erase₂ i j).paint ((Function.Embedding.subtype _).trans d) :=
  batch_peel_pair (c.pairwise_dye d) h

theorem paintG_on : Arr.On (c.paintG d) (c.baseOb) ((c.recolor d).baseOb) :=
  W.η.arr_on (c.paint_on ..)

theorem iso_paintG : (c.paintG d).Iso := W.η.iso_arrT (c.iso_paint ..)

theorem paintG_batch : c.paintG d = batch (c.dyeG d) :=
  Finset.map_ten' _ W.η.arr_one W.η.arr_mulT _ _

theorem paintG_peel [Finite J] {i} (e : Removes i f) :
    c.paintG d = c.dyeG d i * (c.pull f).paintG (f.trans d) := by
  rw [paintG, c.paint_peel d e, W.η.arr_mulT]; rfl

theorem paintG_pair {i j} (h : i ≠ j) :
    c.paintG d = c.dyeG d i * c.dyeG d j *
      (c.erase₂ i j).paintG ((Function.Embedding.subtype _).trans d) := by
  rw [paintG, c.paint_pair d h, W.η.arr_mulT, W.η.arr_mulT]; rfl

theorem paintG_full : (c.paintG d).map c.full = (c.recolor d).full := by
  change (c.paintG d).map c.baseOb.full = (c.recolor d).baseOb.full
  rw [map_full (c.paintG_on d).src, (c.iso_paintG d).epi.im, (c.paintG_on d).tgt]

theorem paintG_map_batch {u : ι → W.G.Cut} (h : ∀ i, u i ≤ (c.fiber i).full) :
    (c.paintG d).map (batch u) = batch (fun i => (c.dyeG d i).map (u i)) := by
  rw [paintG_batch]
  refine Arr.map_ten fun i _ => ?_
  rw [(c.dyeG_on d i).src]; exact h i

theorem paintG_cyl {i U} (hu : U ≤ (c.fiber i).full) :
    (c.paintG d).map (c.cyl i U) = (c.recolor d).cyl i ((c.dyeG d i).map U) := by
  rw [c.cyl_peel (removesSubtype i), c.paintG_peel d (removesSubtype i), map_mul_cut]
  · rw [paintG_full]; rfl
  · rw [(c.dyeG_on d i).src]; exact hu
  · rw [(paintG_on ..).src]; exact le_rfl

variable [L.Ready]

theorem paintG_kAt (b) [L.Mode b] (i P) :
    (c.paintG d).map (c.kAt b i P) = (c.recolor d).kAt b i P := by
  rw [kAt, c.paintG_cyl d (c.needle_le ..), c.dyeG_needle]; rfl

theorem paintG_kAll (b) [L.Mode b] (F) :
    (c.paintG d).map (c.kAll b F) = (c.recolor d).kAll b F := by
  rw [kAll, c.paintG_map_batch d (fun _ => c.needle_le ..)]
  simp_rw [c.dyeG_needle]; rfl

theorem paintG_kernels (F) :
    (c.paintG d).map (c.kernels F) = (c.recolor d).kernels F :=
  c.paintG_kAll d false F

theorem paintG_shades [L.Shaded] (F) :
    (c.paintG d).map (c.shades F) = (c.recolor d).shades F :=
  c.paintG_kAll d true F

theorem paintG_edge {i j} (h : i ≠ j) (P) :
    (c.paintG d).map (c.edge i j P) = (c.recolor d).edge i j P := by
  rw [edge, c.paintG_pair d h, map_mul_cut]
  · rw [dyeG_diag, paintG_full]; rfl
  · rw [src_mul, (c.dyeG_on d i).src, (c.dyeG_on d j).src]; exact c.diag_le ..
  · rw [(paintG_on ..).src]; exact le_rfl

omit [L.Ready] in
theorem paintG_len {X} (h : X ≤ c.full) : len ((c.paintG d).map X) = len X := by
  apply (c.iso_paintG d).mono.len_map
  rw [(c.paintG_on d).src]; exact h

variable [W.Metric]

theorem paintG_sec (E) : (c.paintG d).map (c.sec E) = (c.recolor d).sec E := by
  unfold sec
  rw [(c.iso_paintG d).mono.map_meets, c.paintG_full]
  exact congrArg _ (funext fun ij => c.paintG_edge d ij.2 _)

theorem len_sec_recolor (E) : len ((c.recolor d).sec E) = len (c.sec E) := by
  rw [← c.paintG_sec, c.paintG_len d (c.sec_le E)]

theorem len_sec_eq {e : L.Cloth ι} (h : c.width = e.width) (E) :
    len (c.sec E) = len (e.sec E) := by
  have eq : c.recolor e.color = e := Cloth.ext (c.recolor e.color) rfl h
  rw [← c.len_sec_recolor e.color, eq]

end Cloth
end Weaver
end Conjectures.Bsd.SpineP677.C09.Raw

namespace Conjectures.Bsd.RadcomC08Spine.KernelPrice
open Set Profile
variable {G : QGroup}
variable (k : KernelPrice G) [KernelPriceBasic k]

lemma regular_zero : k.Regular 0 :=
  ⟨lsc_zero, fun w => by rw [KernelPriceBasic.zero]; exact EReal.zero_ne_top⟩

variable {k} {P Q : Profile G}

namespace Regular

lemma sup (h : k.Regular P) (h' : k.Regular Q) : k.Regular (P ⊔ Q) := KernelPriceBasic.regular_sup h h'
lemma inf (h : k.Regular P) (h' : k.Regular Q) : k.Regular (P ⊓ Q) := KernelPriceBasic.regular_inf h h'

omit [KernelPriceBasic k] in
private lemma ne_top_mul (h : k.Regular P) (w : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ↑a * k.cost w P ≠ ⊤ := by
  rw [EReal.mul_ne_top]
  exact ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.mpr ha),
    .inl (EReal.coe_ne_top _), .inr (h.finite w)⟩

lemma rt (h : k.Regular P) (z : Z G) : k.Regular (P.rt z) := by
  refine ⟨h.lsc.rt z, fun w => ?_⟩
  rw [KernelPriceBasic.rt h.lsc]
  exact h.ne_top_mul w z.R_pos.le

lemma ltv (h : k.Regular P) (z : Z G) : k.Regular (P.ltv z) := by
  refine ⟨h.lsc.ltv z, fun w => ?_⟩
  rw [KernelPriceBasic.ltv h.lsc]
  exact h.ne_top_mul w z.R_pos.le

lemma scale (h : k.Regular P) (a : ℝ) : k.Regular (P.scale a) := by
  rcases le_or_gt a 0 with ha|ha
  · have hz : P.scale a = 0 := by
      apply Profile.ext
      intro z
      simp [scale_apply, max_eq_left ha]
    rw [hz]
    exact regular_zero _
  · refine ⟨h.lsc.scale a, fun w => ?_⟩
    rw [← mul_div_cancel₀ w ha.ne', KernelPriceBasic.scale h.lsc _ ha]
    exact h.ne_top_mul _ (sq_nonneg _)

end Regular

variable (k)

lemma layerable : Layerable k.Regular where
  sup := by intro _ _; exact KernelPriceBasic.regular_sup
  inf := by intro _ _; exact KernelPriceBasic.regular_inf
  bump z U hU h δ hh hd := by
    obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    obtain ⟨P, hP, hm, ht⟩ := KernelPriceBasic.exists_thin (k := k) _ (half_pos hr)
    have hhP : 0 < P.height := by
      refine lt_of_le_of_ne P.height_nonneg (Ne.symm ?_)
      rw [Ne, Profile.height_eq_zero]
      intro h0
      simp [h0] at hm
    let c := (h+δ) / P.height
    have hc : 0 < c := div_pos (add_pos hh hd) hhP
    have he : c * P.height = h+δ := div_mul_cancel₀ _ hhP.ne'
    have hsup : h / c < P.height := by
      rw [div_lt_iff₀' hc, he]
      exact lt_add_of_pos_right _ hd
    obtain ⟨x, hx⟩ := (lt_ciSup_iff P.bddAbove).mp hsup
    have hx0 := (div_pos hh hc).trans hx
    let y := x⁻¹ * z
    have hxz : x * y = z := by simp [y]
    have hhP' := (hP.scale c).rt y
    refine ⟨_, hhP', hhP'.lsc, ?_, ?_, ?_⟩
    · intro t ht'
      rw [mem_support, rt_apply, scale_apply_of_nonneg _ hc.le,
        mul_pos_iff_of_pos_left hc] at ht'
      apply hr'
      rw [Metric.mem_closedBall, ← hxz, ← dist_mul_right _ _ y⁻¹, mul_inv_cancel_right]
      calc
        _ ≤ dist (t*y⁻¹) 1 + dist x 1 := dist_triangle_right _ _ _
        _ ≤ r/2 + r/2 := add_le_add (ht.dist_le ht') (ht.dist_le hx0)
        _ = _ := add_halves r
    · rw [height_le_iff]
      intro t
      rw [rt_apply, scale_apply_of_nonneg _ hc.le, ← he]
      exact mul_le_mul_of_nonneg_left (P.le_height _) hc.le
    · rw [rt_apply, ← hxz, mul_inv_cancel_right, scale_apply_of_nonneg _ hc.le]
      exact (div_lt_iff₀' hc).mp hx

lemma exhaust_regular {P : Profile G} (h : P.Lsc) :
    ∃ s, Exhausts s P ∧ ∀ n, k.Regular (s n) :=
  k.layerable.exhaust h

lemma dense_regular : Dense {P : Profile G | k.Regular P} :=
  k.layerable.dense.mono (show {P : Profile G | k.Regular P ∧ P.Lsc} ⊆ {P | k.Regular P} from fun _ h => h.1)

end Conjectures.Bsd.RadcomC08Spine.KernelPrice

local instance {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (R : Rotor W G)
    [R.Law] [HasTapes R] : KernelPriceBasic (price R) := (Conjectures.Bsd.SpineP677.C09.Raw.price_spec R).basic

/- C09/Base/Raw -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open scoped Classical

variable {ι : Type} {G : QGroup} {W : Coh} [W.Core] (L : Weaver W G)
variable {κ : Type}

section Definitions
variable [Finite ι]

/-- One choice of tagged product. -/
def fabric (w : ι → ℝ) : L.Cloth ι :=
  ⟨palette ι, w⟩

/-- Volume in actual widths. -/
def raw (E : Edges ι (Profile G)) (w : ι → ℝ) : ℝ :=
  len ((fabric L w).sec E)

/-- Volume in effective widths. -/
def vol (E : Edges ι (Profile G)) (k : ι → ℝ) : ℝ :=
  raw L E (k + E.cost)

lemma raw_nonneg (E : Edges ι (Profile G)) (w) : 0 ≤ raw L E w :=
  Cut.len_nonneg _

lemma vol_nonneg (E : Edges ι (Profile G)) (k) : 0 ≤ vol L E k :=
  raw_nonneg ..

end Definitions

variable [L.Ready]

section Algebra

/-- Color choice doesn't matter. -/
lemma len_sec [Finite ι] {L : Weaver W G} [L.Ready] (c : L.Cloth ι) (E) :
    len (c.sec E) = raw L E c.width :=
  c.len_sec_eq (e := fabric L c.width) rfl E

lemma raw_bound [Fintype ι] (E : Edges ι (Profile G)) (w) :
    raw L E w ≤ ∏ i, max (w i) 0 := by
  have h := len_mono ((fabric L w).sec_le E)
  rw [Cloth.len_full, Cloth.r_obj_univ] at h
  exact h

lemma raw_zero [Fintype ι] (w : ι → ℝ) :
    raw L 0 w = ∏ i, max (w i) 0 := by
  rw [raw, Cloth.sec_zero, Cloth.len_full, Cloth.r_obj_univ]
  rfl

lemma vol_zero [Fintype ι] (k : ι → ℝ) :
    vol L 0 k = ∏ i, max (k i) 0 := by
  rw [vol, Edges.cost_zero, add_zero, raw_zero]

variable [Finite ι]

lemma raw_vanish (E : Edges ι (Profile G)) {w : ι → ℝ} {i : ι} (h : w i ≤ 0) :
    raw L E w = 0 := by
  let := Fintype.ofFinite ι
  refine le_antisymm ((raw_bound ..).trans_eq ?_) (raw_nonneg ..)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right h)

omit [L.Ready] in
lemma raw_anti {E F : Edges ι (Profile G)} (h : ∀ i j, E i j ≤ F i j) (w) :
    raw L F w ≤ raw L E w :=
  len_mono ((fabric L w).sec_anti h)

variable [Finite κ]

lemma raw_reindex (E : Edges ι (Profile G)) (f : κ ≃ ι) (w) :
    raw L (E.submatrix f) (w ∘ f) = raw L E w := by
  symm
  rw [raw, (fabric L w).sec_reindex (f := f.toEmbedding) f.surjective, len_sec]
  rfl

lemma vol_reindex (E : Edges ι (Profile G)) (f : κ ≃ ι) (k) :
    vol L (E.submatrix f) (k ∘ f) = vol L E k := by
  rw [vol, Edges.cost_reindex]
  exact raw_reindex L E f (k + E.cost)

lemma raw_block (E : Edges ι (Profile G)) (F : Edges κ (Profile G)) (w v) :
    raw L (E.block F 0) (Sum.elim w v) = raw L E w * raw L F v := by
  let f : ι ↪ ι ⊕ κ := ⟨Sum.inl, Sum.inl_injective⟩
  let g : κ ↪ ι ⊕ κ := ⟨Sum.inr, Sum.inr_injective⟩
  have hd : Divides f g := ⟨fun _ _ e => (by cases e), by
    rintro (i | j)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨j, rfl⟩⟩
  rw [raw, Cloth.sec_split _ hd (fun _ _ => rfl),
    Cut.len_mul (Cloth.sec_le ..) (Cloth.sec_le ..), len_sec, len_sec]
  rfl

lemma vol_block (E : Edges ι (Profile G)) (F : Edges κ (Profile G)) (k l) :
    vol L (E.block F 0) (Sum.elim k l) = vol L E k * vol L F l := by
  have h : Sum.elim k l + Sum.elim E.cost F.cost = Sum.elim (k + E.cost) (l + F.cost) := by
    funext i
    cases i <;> rfl
  rw [vol, Edges.cost_block_zero, h, raw_block]
  rfl

end Algebra

/-! ### Integration -/

variable [Finite ι]

/-- Product for the remaining section, using the same colors as `fabric`. -/
def leaves (i : ι) (v : {j // j ≠ i} → ℝ) : L.Cloth {j // j ≠ i} :=
  ⟨(Function.Embedding.subtype _).trans (palette ι), v⟩

def opp (E : Edges ι (Profile G)) (i : ι) (v : {j // j ≠ i} → ℝ) (z : Z G) : W.G.Cut :=
  (leaves L i v).sec (E.erase i) ⊓ (leaves L i v).kernels fun j => (E i j).rt z

private lemma capAt_clip {A} (hA : W.Neutral A) (X : W.G.Cut) {q : ℝ} (hq : 0 < q) (w : ℝ) :
    W.capAt q A X w = W.capAt q A X (max w 0) := by
  rcases le_total w 0 with h|h
  · rw [max_eq_right h, Coh.capAt, Coh.capAt, mul_zero, hA.cap_zero,
      hA.cap_nonpos _ (mul_nonpos_of_nonneg_of_nonpos hq.le h)]
  · rw [max_eq_left h]

variable {L} [W.Scaled] {R : Rotor W G} [R.Law] [HasTapes R]
variable {E : Edges ι (Profile G)}

lemma integrate (h : L.Normal R) (hE : E.Lsc) (i : ι) (w) (z : Z G) :
    raw L E w =
      W.capAt z.R (leaves L i (verase w i)).obj (opp L E i (verase w i) z) (w i) := by
  let c := leaves L i (verase w i)
  have hm := c.clear_sec (E.erase i)
  have eq := (star_spec ((fabric L w).normal h i)).clear
    (c.input_net h hm.reg) (c.clear_net hm)
    (P := fun j => E i j) (fun j => hE i j) z
  rw [c.net_kernel hm.le] at eq
  rw [raw, Cloth.sec_peel _ (removesSubtype i), capAt_clip c.neutral _ z.R_pos]
  exact eq.symm

lemma integrate_one (h : L.Normal R) (hE : E.Lsc) (i : ι) (w) :
    raw L E w =
      W.cap (leaves L i (verase w i)).obj (opp L E i (verase w i) 1) (w i) := by
  rw [integrate h hE i w 1, Z.R_one, Coh.capAt_one]

private lemma raw_atOne (h : L.Normal R) (hE : E.Lsc) (i : ι) (w) (s : ℝ) :
    raw L E (w + atOne i s) =
      W.cap (leaves L i (verase w i)).obj (opp L E i (verase w i) 1) (w i + s) := by
  rw [integrate_one h hE i, verase_add, verase_atOne, add_zero, Pi.add_apply, atOne_self]

lemma raw_convex (h : L.Normal R) (hE : E.Lsc) (w) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => raw L E (w + atOne i s)) := by
  simp_rw [raw_atOne h hE]
  have hc := (leaves L i (verase w i)).bundle.convexOn_cap (opp L E i (verase w i) 1)
  refine ⟨convex_univ, fun {x} _ {y} _ {a b} ha hb hab => ?_⟩
  have he : w i + (a • x + b • y) = a • (w i + x) + b • (w i + y) := by
    rw [smul_add, smul_add, add_add_add_comm (a • (w i)), ← add_smul, hab, one_smul]
  dsimp only
  rw [he]
  exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma vol_convex (h : L.Normal R) (hE : E.Lsc) (k) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => vol L E (k + atOne i s)) := by
  unfold vol
  simp_rw [add_right_comm k (atOne i _) E.cost]
  exact raw_convex h hE _ i

/-- Secants bounded by opposite rank. -/
lemma raw_secant (h : L.Normal R) (hE : E.Lsc) (w) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    raw L E (w + atOne i s) - raw L E w ∈
      Set.Icc 0 (s * len (opp L E i (verase w i) 1)) := by
  rw [raw_atOne h hE, integrate_one h hE i w]
  have hl : w i ≤ w i + s := le_add_of_nonneg_right hs
  have hb := (leaves L i (verase w i)).bundle
  refine ⟨sub_nonneg.mpr (hb.monotone_cap _ hl), ?_⟩
  linarith only [hb.antitone_sub_cap (opp L E i (verase w i) 1) hl]

/-! ### Continuity -/

lemma raw_widthFn (h : L.Normal R) (hE : E.Lsc) : WidthFn (raw L E) where
  vanish := raw_vanish L E
  secant w i _ hs := by
    have hl := raw_secant h hE w i hs
    refine ⟨hl.1, hl.2.trans (mul_le_mul_of_nonneg_left ?_ hs)⟩
    let := Fintype.ofFinite {j // j ≠ i}
    refine (len_mono (inf_le_left.trans (Cloth.sec_le ..))).trans ?_
    rw [Cloth.len_full, Cloth.r_obj_univ]
    exact le_budget _

lemma tendsto_raw (h : L.Normal R) {E : ℕ → Edges ι (Profile G)}
    {F : Edges ι (Profile G)} (he : ∀ n, (E n).Lsc)
    (hm : ∀ i j, Monotone (fun n => E n i j))
    (hl : ∀ i j z, Tendsto (fun n => E n i j z) atTop (𝓝 (F i j z)))
    {w : ℕ → ι → ℝ} {v : ι → ℝ} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => raw L (E n) (w n)) atTop (𝓝 (raw L F v)) := by
  have hfix : Tendsto (fun n => raw L (E n) v) atTop (𝓝 (raw L F v)) :=
    continuous_len.continuousAt.tendsto.comp ((fabric L v).tendsto_sec he hm hl)
  have hsub := WidthFn.sub_tendsto (fun n => raw_widthFn h (he n)) hw tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hsub.add hfix

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula

/- C09/Base/Deletion -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open scoped Classical

variable {ι : Type} {G : QGroup} {W : Coh} [W.Core] [W.Scaled]
variable {R : Rotor W G} [R.Law] [HasTapes R]

section Deletion

variable [Finite ι]

private lemma exchange_net {N : KNet W G ι} (hN : N.Input R)
    {T T' : Kernel W G} (hT : T.Normal R) (hT' : T'.Normal R)
    {Q Q' : Profile G} (hQ : (Conjectures.Bsd.RadcomC08Spine.price R).Regular Q) (hQ' : (Conjectures.Bsd.RadcomC08Spine.price R).Regular Q')
    (he : len (T.ker Q) = len (T'.ker Q'))
    {P : ι → Profile G} (hP : ∀ i, (P i).Lsc) :
    len (N.diag T (T.ker Q) P) = len (N.diag T' (T'.ker Q') P) := by
  have h := (star_spec hT).late hQ.lsc (kernel_regular hT.toInput hQ) hN hP
  rw [he] at h
  exact tendsto_nhds_unique h ((star_spec hT').late hQ'.lsc (kernel_regular hT'.toInput hQ') hN hP)

variable {L : Weaver W G} [L.Ready] {E : Edges ι (Profile G)}

private lemma exchange (h : L.Normal R) (hE : E.Lsc) (i : ι) {c c' : L.Cloth ι}
    (hc : c.erase i = c'.erase i) {F F' : ι → Profile G}
    (hf : verase F i = verase F' i)
    (hr : ∀ j, (Conjectures.Bsd.RadcomC08Spine.price R).Regular (F j)) (hr' : (Conjectures.Bsd.RadcomC08Spine.price R).Regular (F' i))
    (hw : c.width i - (F i).mass = c'.width i - (F' i).mass) :
    len (c.sec E ⊓ c.kernels F) = len (c'.sec E ⊓ c'.kernels F') := by
  let f : {j // j ≠ i} ↪ ι := Function.Embedding.subtype _
  change c.pull f = c'.pull f at hc
  change F ∘ f = F' ∘ f at hf
  have hd : Removes i f := removesSubtype i
  rw [c.sec_kernels_peel hd, c'.sec_kernels_peel hd, ← hc, ← hf]
  apply exchange_net _ (c.normal h i) (c'.normal h i) (hr i) hr' _ (fun j => hE i (f j))
  · apply (c.pull f).input_net h
    refine (Cloth.reg_sec ..).inf ((c.pull f).reg_kernels_of ?_)
    exact fun j => kernel_regular ((c.pull f).normal h j).toInput (hr _)
  · rw [Cloth.len_slot_ker, Cloth.len_slot_ker, hw]

private lemma deletion_aux (h : L.Normal R) (hE : E.Lsc) (s : Finset ι)
    (c : L.Cloth ι) (F : ι → Profile G)
    (hr : ∀ j, (Conjectures.Bsd.RadcomC08Spine.price R).Regular (F j)) (hz : ∀ j ∉ s, F j = 0) :
    len (c.sec E ⊓ c.kernels F) = raw L E (fun j => c.width j - (F j).mass) := by
  induction s using Finset.induction_on generalizing c F with
  | empty =>
    have hf : F = 0 := funext fun j => hz j (Finset.notMem_empty _)
    rw [hf, c.kernels_zero, inf_eq_left.mpr (c.sec_le E), len_sec]
    simp
  | @insert i s _ ih =>
    let F' (j) := if j = i then 0 else F j
    let c' : L.Cloth ι :=
      ⟨c.color, fun j => if j = i then c.width j - (F j).mass else c.width j⟩
    have hc : c.erase i = c'.erase i :=
      Cloth.ext (c.erase i) rfl (funext fun j => (ite_eq_right j.2).symm)
    have hf : verase F i = verase F' i :=
      funext fun j => (ite_eq_right j.2).symm
    have hr' (j) : (Conjectures.Bsd.RadcomC08Spine.price R).Regular (F' j) := by
      dsimp [F']
      split
      · exact (Conjectures.Bsd.RadcomC08Spine.price R).regular_zero
      · exact hr j
    have hz' (j) (hj : j ∉ s) : F' j = 0 := by
      by_cases he : j = i
      · exact ite_eq_left he
      rw [show F' j = F j from ite_eq_right he]
      exact hz j (by simp [he, hj])
    have hw (j) : c.width j - (F j).mass = c'.width j - (F' j).mass := by
      by_cases he : j = i <;> simp [c', F', he]
    rw [exchange h hE i hc hf hr (hr' i) (hw i), ih c' F' hr' hz', funext hw]

/-- Ordinary deletion for arbitrary profile kernels. -/
lemma deletion (h : L.Normal R) (hE : E.Lsc) (c : L.Cloth ι) (F : ι → Profile G) :
    len (c.sec E ⊓ c.kernels F) = raw L E (fun j => c.width j - (F j).mass) := by
  have hd : Dense (Set.univ.pi fun _ : ι => {P | (Conjectures.Bsd.RadcomC08Spine.price R).Regular P}) :=
    dense_pi _ (fun _ _ => (Conjectures.Bsd.RadcomC08Spine.price R).dense_regular)
  revert F
  refine hd.induction ?_ (isClosed_eq ?_ ?_)
  · intro F hf
    apply deletion_aux h hE (indices ι) c F (fun j => hf j (Set.mem_univ _))
    intro j hj
    exact absurd (mem_indices j) hj
  · exact continuous_len.comp (continuous_const.inf c.continuous_kernels)
  · exact (raw_widthFn h hE).continuous.comp
      (continuous_pi fun j =>
        continuous_const.sub (Profile.continuous_mass.comp (continuous_apply j)))

/-- Opposite rank keeps effective widths. -/
lemma len_opp (h : L.Normal R) (hE : E.Lsc) (k) (i : ι) (z : Z G) :
    len (opp L E i (verase (k + E.cost) i) z) = vol L (E.erase i) (verase k i) := by
  rw [opp, deletion h (hE.erase i), vol]
  congr 1
  funext j
  change k j + E.cost j - ((E i j).rt z).mass = k j + (E.erase i).cost j
  rw [Edges.cost_erase, Profile.mass_rt, add_sub_assoc]

end Deletion

/-! ### Effective widths -/

variable {L : Weaver W G} [L.Ready]

lemma vol_secant [Finite ι] (h : L.Normal R) {E : Edges ι (Profile G)} (hE : E.Lsc)
    (k) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    vol L E (k + atOne i s) - vol L E k ∈ Set.Icc 0 (s * vol L (E.erase i) (verase k i)) := by
  rw [vol.eq_def L E (k + _), add_right_comm, ← len_opp h hE _ i 1]
  exact raw_secant h hE _ i hs

lemma vol_vanish (h : L.Normal R) [Fintype ι] {E : Edges ι (Profile G)} (hE : E.Lsc)
    (k : ι → ℝ) (i : ι) (hk : k i ≤ 0) : vol L E k = 0 := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    cases subsingleton_or_nontrivial ι
    · have hz : E.cost i = 0 := by
        rw [Edges.cost_eq]
        apply Finset.sum_eq_zero
        intro j _
        rw [Subsingleton.elim j i, E.diag, Profile.mass_zero]
      exact raw_vanish L E (i := i) (by simpa only [Pi.add_apply, hz, add_zero])
    -- Apply integration at a different vertex; the opposite has
    -- zero rank by deletion and induction.
    obtain ⟨j, hj⟩ := exists_ne i
    have hl : Fintype.card {u // u ≠ j} < n :=
      hn ▸ Fintype.card_subtype_lt (x := j) (not_not_intro rfl)
    have h0 := ih _ hl (hE.erase j) (verase k j) ⟨i, hj.symm⟩ hk rfl
    refine le_antisymm ?_ (vol_nonneg ..)
    rw [vol, integrate_one h hE j]
    refine ((leaves L j _).neutral.cap_le ..).trans_eq ?_
    rw [len_opp h hE, h0, mul_zero]

lemma vol_le_mul [Fintype ι] (h : L.Normal R) {E : Edges ι (Profile G)} (hE : E.Lsc)
    (k) (i : ι) :
    vol L E k ≤ max (k i) 0 * vol L (E.erase i) (verase k i) := by
  let s := max (k i) 0
  let k' := k - atOne i s
  have hi : k' i ≤ 0 := by
    rw [show k' i = k i - s by simp [k']]
    exact sub_nonpos.mpr (le_max_left ..)
  have hu : verase k' i = verase k i := by funext j; simp [k', j.2]
  have hb := (vol_secant h hE k' i (show 0 ≤ s from le_max_right ..)).2
  rwa [vol_vanish h hE k' i hi, hu, sub_zero, show k' + atOne i s = k from sub_add_cancel ..] at hb

lemma vol_bound (h : L.Normal R) [Fintype ι] {E : Edges ι (Profile G)} (hE : E.Lsc) (k) :
    vol L E k ≤ ∏ i, max (k i) 0 := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    rcases isEmpty_or_nonempty ι with hem|⟨⟨i⟩⟩
    · simpa [vol] using raw_bound L E (k + E.cost)
    have hl : Fintype.card {u // u ≠ i} < n :=
      hn ▸ Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    exact (vol_le_mul h hE k i).trans (mul_le_mul_of_nonneg_left
      (ih _ hl (hE.erase i) (verase k i) rfl) (le_max_right ..))

/-! ### Scaling -/

variable [Fintype ι]

/-- Scaling actual width and translating incident profiles.
The opposite keeps all actual widths; compare its capacities with
and without a translation. -/
lemma raw_scale_one (h : L.Normal R) {E F : Edges ι (Profile G)} (hE : E.Lsc) (hF : F.Lsc)
    (i : ι) (z : Z G)
    (hoff : E.erase i = F.erase i)
    (htr : ∀ j, j ≠ i → (E i j).rt z = F i j)
    (w w' : ι → ℝ) (hout : verase w i = verase w' i)
    (hw : w' i = z.R * w i) :
    raw L F w' = z.R * raw L E w := by
  have ho (v) : opp L E i v z = opp L F i v 1 := by
    rw [opp, opp, hoff]
    congr 2
    funext j
    rw [Profile.rt_one]
    exact htr j j.2
  rw [integrate_one h hF i, integrate h hE i w z, hout, ho, hw, W.mul_capAt z.R_pos.ne']

private def stretch (r w : ι → ℝ) (i : ι) : ℝ := Real.exp (r i) * w i

private lemma raw_scale_packet (h : L.Normal R)
    (B : Edges ι Packet) (i : ι) (s : ℝ) (w : ι → ℝ) :
    raw L ((B.rescale (atOne i s)).profile G) (stretch (atOne i s) w) =
      Real.exp s * raw L (B.profile G) w := by
  apply raw_scale_one h (B.profile_lsc G) ((B.rescale _).profile_lsc G) i (Z.tau s)
  · apply Edges.ext
    intro j k
    simp [j.2, k.2]
  · intro j hj
    simp [hj, Packet.biscale_zero_right _ _ G, Packet.profile_rt]
  · funext j
    simp [stretch, j.2]
  · rw [stretch, atOne_self]; rfl

private lemma raw_scale (h : L.Normal R)
    (B : Edges ι Packet) (r w : ι → ℝ) :
    raw L ((B.rescale r).profile G) (stretch r w) =
      Real.exp (∑ i, r i) * raw L (B.profile G) w := by
  let f (s : Finset ι) := ∑ i ∈ s, atOne i (r i)
  have hs (s : Finset ι) :
      raw L ((B.rescale (f s)).profile G) (stretch (f s) w) =
        Real.exp (∑ i ∈ s, r i) * raw L (B.profile G) w := by
    induction s using Finset.induction_on with
    | empty =>
      have e : stretch 0 w = w := by funext i; simp [stretch]
      simp [f, e]
    | @insert i s hi ih =>
      have e : f (insert i s) = f s + atOne i (r i) := by
        rw [add_comm]; exact Finset.sum_insert hi
      have add (u v) : stretch (u + v) w = stretch v (stretch u w) := by
        funext j
        rw [add_comm u v]
        simp [stretch, Real.exp_add, mul_assoc]
      rw [e, ← Edges.rescale_rescale, add, raw_scale_packet h, ih, Finset.sum_insert hi,
        Real.exp_add, mul_assoc]
  simpa only [f, sum_atOne] using hs Finset.univ

lemma vol_scale (hG : G.Full) (h : L.Normal R) (B : Edges ι Packet) (k r : ι → ℝ) :
    vol L ((B.rescale r).profile G) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * vol L (B.profile G) k := by
  rw [vol, vol, ← raw_scale h]
  congr 1
  rw [Edges.cost_profile _ hG, Edges.cost_profile _ hG]
  funext i
  simp [stretch, mul_add]

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula

/- C09/Base/Basic -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory

variable {G : QGroup} {W : Coh} [W.Core]

/-- Deletion with simultaneous shade and ordinary kernels. -/
def Mixed (L : Weaver W G) : Prop :=
  ∀ {ι : Type} [Finite ι] (c : L.Cloth ι)
      {E : Edges ι (Profile G)}, E.Lsc → ∀ (F H : ι → Profile G),
    len (c.sec E ⊓ c.kernels F ⊓ c.shades H) =
      raw L E (fun i => c.width i - (F i).mass - (H i).mass)

private def sky (L : Weaver W G) (R : Rotor W G) (a : ℕ) (C : ℝ) : Sky G a where
  vol := vol L
  regular := (Conjectures.Bsd.RadcomC08Spine.price R).Regular
  price w P := ((Conjectures.Bsd.RadcomC08Spine.price R).cost w P).toReal
  layer w P Q :=
    (W.slope (W.cell (L.tape 0 w).obj ((L.tape 0 w).ker Q) ((L.tape 0 w).ker P))).μ
  C := C

variable {L : Weaver W G} {R : Rotor W G} {a : ℕ} {C : ℝ}

private lemma sky_raw {ι : Type} [Finite ι] (E : Edges ι (Profile G)) (w) :
    (sky L R a C).raw E w = raw L E w := by
  change vol L _ _ = _
  rw [vol, sub_add_cancel]

variable [W.Scaled] [R.Law] [HasTapes R]

private lemma price (h : L.Normal R) (c w : ℝ) {P} (hP : (Conjectures.Bsd.RadcomC08Spine.price R).Regular P) :
    (sky L R a C).price w P = -W.deg (L.tape c w).obj ((L.tape c w).ker P) := by
  exact h.tape_price c w hP

private lemma layer (h : L.Normal R) (c w : ℝ) {P Q}
    (hP : (Conjectures.Bsd.RadcomC08Spine.price R).Regular P) (hQ : (Conjectures.Bsd.RadcomC08Spine.price R).Regular Q) (hle : P ≤ Q) :
    (sky L R a C).layer w P Q =
      (W.slope (W.cell (L.tape c w).obj ((L.tape c w).ker Q) ((L.tape c w).ker P))).μ := by
  have hi := (h.normal 0 w).toInput
  have hl := hi.toBasic.ker_anti hle
  have hb := (h.normal c w).neutral.bundle
  have ret := L.retag_on 0 c w
  have iso := L.iso_retag 0 c w
  have hs : W.Saturated (L.tape c w).obj (L.retag 0 c w).im := by
    rw [iso.epi.im, ret.tgt]; exact W.saturated_full _
  obtain ⟨g, hg, hgi⟩ := (kernel_regular hi hQ).cell_iso_mono (kernel_regular hi hP) hl ret iso.mono hs hb
  rw [← retagG, retagG_ker, retagG_ker] at hg
  exact congrArg SLaw.μ (W.slope_iso ((kernel_regular hi hQ).cell (kernel_regular hi hP) hl) hg hgi)

private lemma layer_law (h : L.Normal R) {P Q}
    (hP : (Conjectures.Bsd.RadcomC08Spine.price R).Regular P) (hQ : (Conjectures.Bsd.RadcomC08Spine.price R).Regular Q) (hle : P ≤ Q)
    {w : ℝ} (hw : Q.mass < w) :
    let S := sky L R a C
    IsFiniteMeasure (S.layer w P Q) ∧
    (S.layer w P Q).real Set.univ = Q.mass - P.mass ∧
    Integrable id (S.layer w P Q) ∧
    (∫ x, x ∂S.layer w P Q) = S.price w Q - S.price w P := by
  have hi := (h.normal 0 w).toInput
  have hl := hi.toBasic.ker_anti hle
  have hb := (kernel_regular hi hQ).cell (kernel_regular hi hP) hl
  let T := L.tape 0 w
  have rk (X : Profile G) (hX : X ≤ Q) : len (T.ker X) = w - X.mass := by
    have hm := (Profile.mass_mono hX).trans hw.le
    have hw' := X.mass_nonneg.trans hm
    rw [hi.len_ker, show T.width = w from max_eq_left hw', show T.ρ = 1 from rfl,
      max_eq_left (sub_nonneg.mpr hm), one_mul]
  let ν := W.slope (W.cell T.obj (T.ker Q) (T.ker P))
  refine ⟨ν.finite, ?_, ν.integrable, ?_⟩
  · change ν.mass = _
    rw [hb.slope_mass, (kernel_regular hi hQ).r_cell (kernel_regular hi hP) hl, rk P hle, rk Q le_rfl]
    ring
  · change ν.moment = _
    rw [hb.slope_moment, (kernel_regular hi hQ).d_cell (kernel_regular hi hP) hl, price h 0 w hQ, price h 0 w hP]
    ring

variable [L.Ready]

private lemma link (h : L.Normal R) (hs : L.Shaded) (hm : Mixed L) :
    L.Link R (sky L R a C) where
  toNormal := h
  ready := ‹_›
  shaded := hs
  regular := rfl
  reg c w _ hP := h.reg c w hP
  price := price h
  layer := layer h
  len_sec c _ _ := by rw [len_sec, sky_raw]
  deletion c _ hE F H := by rw [hm c hE F H, sky_raw]
  tendsto_raw he hm hl _ _ hw := by simpa only [sky_raw] using tendsto_raw h he hm hl hw

/-- Given mixed deletion on a normalized family, there is a Sky
with the basic volume laws, linked to that family. -/
theorem exists_sky (hG : G.Full) (ha : 0 < a) (hb : PacketBound a (Conjectures.Bsd.RadcomC08Spine.price R).cost)
    (h : L.Normal R) (hs : L.Shaded) (hm : Mixed L) :
    ∃ S : Sky G a, L.Link R S ∧ S.Basic := by
  have hpkt := packet_regular hb hG
  obtain ⟨C, hC, henergy⟩ := hb
  refine ⟨sky L R a C, link h hs hm, {
    full' := hG
    pos' := ha
    C_nonneg' := hC
    nonneg := vol_nonneg L
    bound := vol_bound h
    zero := vol_zero L
    secant := vol_secant h
    convex := vol_convex h
    reindex := fun _ => vol_reindex L _
    block := fun _ _ => vol_block L _ _
    raw_le := fun _ _ hle w => by rw [sky_raw, sky_raw]; exact raw_anti L hle w
    scale := vol_scale hG h
    energy_est := fun p _ ht => (henergy p ht).2.2
    regular_lsc := KernelPrice.Regular.lsc
    regular_profile := hpkt
    chain := ?_
    layer_law := layer_law h
  }⟩
  intro P Q hP hQ hle ε hε
  obtain ⟨n, g, h0, hn, hmono, -, hreg, hthin⟩ := (Conjectures.Bsd.RadcomC08Spine.price R).layerable.chain hP hQ hle hε
  refine ⟨n, g, h0, hn, fun i hi => ⟨hmono (Nat.le_succ i), hreg i, ?_⟩⟩
  obtain ⟨z, -, hz, -⟩ := hthin i hi
  exact ⟨z, hz⟩

end Conjectures.Bsd.SpineP677.C09.Raw.Weaver.Formula

end
