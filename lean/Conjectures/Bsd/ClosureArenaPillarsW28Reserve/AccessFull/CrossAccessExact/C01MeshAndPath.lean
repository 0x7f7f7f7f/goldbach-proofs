import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFixed.PF05PriceTheoryFixed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC06AreaDense
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.FsRebuild.FRCoarse03

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
ShaFiniteness/Cross. Mesh, Scan, Bar, Sweep, Comparison, Rebate and Budget.
-/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.ShaOpsExactSupportsFull

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross


structure Mesh (d : ℝ) where
  pos : 0 < d
  grid : Levels
  hi : grid.hi = 0
  jump (i) : grid.jump i = d

namespace Mesh

variable {d : ℝ} (m : Mesh d)

def T : ℝ := -m.grid.lo

def time (i : Fin (m.grid.n+1)) : ℝ := -m.grid.val i

theorem score (i) : m.grid.val i = -m.time i := by rw [time, neg_neg]

theorem lo : m.grid.lo = -m.T := by rw [T, neg_neg]

@[simp] theorem time_zero : m.time 0 = m.T := rfl

@[simp] theorem time_last : m.time (.last _) = 0 := by
  change -m.grid.hi = 0
  rw [m.hi, neg_zero]

theorem step (i : Fin m.grid.n) : m.time i.castSucc = m.time i.succ + d := by
  have h := m.jump i
  rw [Levels.jump, m.score, m.score] at h
  linarith only [h]

theorem anti : Antitone m.time :=
  fun _ _ h => neg_le_neg (m.grid.strictMono.monotone h)

theorem time_nonneg (i) : 0 ≤ m.time i :=
  (m.time_last).ge.trans (m.anti (Fin.le_last _))

theorem exists_long (hd : 0 < d) (w : ℝ) : ∃ m : Mesh d, w ≤ m.T := by
  obtain ⟨n, hn⟩ := exists_nat_gt (w / d)
  let g := Levels.uniform n (-(n*d)) d hd
  have jump (i : Fin g.n) : g.jump i = d := by
    change (-(n*d) + (i.succ.val : ℝ) * d) - (-(n*d) + (i.castSucc.val : ℝ) * d) = d
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨⟨hd, g, by simp [Levels.hi, g, Levels.uniform], jump⟩, ?_⟩
  simpa [T, g, Levels.lo, Levels.uniform] using ((div_lt_iff₀ hd).mp hn).le

variable [FlagTheory.{1}] {X Y : Type 1} [Flags X] [Flags Y]

/-- A flag and its cuts in the given grid. At gap `i`, the cut is taken at
time `i.succ` (the earlier time, higher score); in applications, we are
interested in the data revealed in this gap. -/
structure Data (x : X) (f : Fin m.grid.n → Obj X) : Prop where
  supports : SupportsExact m.grid x
  cut_eq (i : Fin m.grid.n) : cut x (m.grid.val i.succ) = f i

theorem data_flag {f : Fin m.grid.n → Obj X} (hf : Antitone f) :
    m.Data (m.grid.flag f) f :=
  ⟨m.grid.supports_flag _, m.grid.cut_flag hf⟩

namespace Data

variable {m} {x y : X} {f g : Fin m.grid.n → Obj X}

lemma supported (h : m.Data x f) : m.grid.Supports' x := h.supports

theorem via {c : ℝ} {p : Obj X → Obj Y} (hx : m.Data x f) (hp : Push c p) :
    m.Data (push p x : Y) (fun i => p (f i)) where
  supports := hx.supported.push hp
  cut_eq i := by rw [push_cut hp, hx.cut_eq]

theorem d1_eq (hx : m.Data x f) (hy : m.Data y g) :
    d1 x y = d * ∑ i, dist (f i) (g i) := by
  simp only [hx.supported.d1_eq hy.supported, jump, hx.cut_eq, hy.cut_eq, Finset.mul_sum]

theorem spread_eq (hx : m.Data x f) {h : Obj X → ℝ} (hb : h ⊥ = 0) (ht : h ⊤ = 0) :
    spread h x = d * ∑ i, h (f i) := by
  simp only [hx.supported.spread_eq hb, ht, mul_zero, zero_add, jump, hx.cut_eq, Finset.mul_sum]

theorem pair_eq (hx : m.Data x f) (Z : Obj X) :
    pair x (ind Z) = -m.T * len Z + d * ∑ i, len (f i ⊓ Z) := by
  simp only [hx.supported.pair_ind_eq, lo, jump, hx.cut_eq, Finset.mul_sum]

theorem len_eq (hx : m.Data x f) :
    len x = -m.T * rate X + d * ∑ i, len (f i) := by
  simp only [hx.supported.len_eq, lo, jump, hx.cut_eq, Finset.mul_sum]

/-- Distance estimate by sandwiching. -/
theorem dist_le (hx : m.Data x f) (hy : InCap (-m.T) 0 y) {μ : ℝ} (hμ : 0 ≤ μ)
    (hl : ∀ i, cut y (μ - m.time i.succ) ≤ f i)
    (hr : ∀ i, f i ≤ cut y (-m.time i.castSucc)) :
    dist x y ≤ √(rate X) * (μ + d) := by
  have h : 0 ≤ μ + d := add_nonneg hμ m.pos.le
  rw [← AR.dist_inf_sup]
  refine (dist_mono_left (inf_le_left.trans le_sup_left)
    (z := shift (x ⊓ y) (μ+d)) ?_).trans_eq ?_
  · rw [shift_inf, sup_le_iff, le_inf_iff, le_inf_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact le_shift _ h
    · refine le_iff_cut.mpr fun s => ?_
      rw [cut_shift]
      cases s using m.grid.cases with
      | lo l =>
        rw [anchor_le_iff'.mp (le_trans (anchor_mono _) hy.1)]
        · exact le_top
        · rw [m.lo] at l
          linarith
      | hi l => rw [hx.supported.hi l]; exact bot_le
      | gap i l r =>
        rw [hx.supported.gap i l r, hx.cut_eq]
        refine (hr i).trans (antitone_cut' y ?_)
        rw [m.score] at r
        linarith [m.step i]
    · refine le_iff_cut.mpr fun s => ?_
      rw [cut_shift]
      generalize e : s - (μ + d) = t
      cases t using m.grid.cases with
      | lo l => rw [hx.supported.lo l]; exact le_top
      | hi l =>
        rw [m.hi] at l
        rw [le_anchor_iff'.mp hy.2 _ (by linarith)]
        exact bot_le
      | gap i l r =>
        rw [hx.supported.gap i l r, hx.cut_eq]
        refine le_trans (antitone_cut' y ?_) (hl i)
        rw [m.score] at l
        linarith [m.step i]
    · exact le_shift _ h
  · rw [dist_comm, dist_to_shift, abs_of_nonneg h]

end Data

/-! ## The sliding mask

Each step, the mask grows from the originally given mask towards the whole slot:
we absorb price cuts once they're ripe to reach full slot rank by evaluation.
-/

def mask (μ : ℝ) (y : X) (M : Obj X) (i : Fin (m.grid.n+1)) : Obj X :=
  M ⊔ cut y (μ - m.time i)

theorem mask_anti (μ : ℝ) (y : X) (M : Obj X) : Antitone (m.mask μ y M) :=
  fun _ _ h => sup_le_sup le_rfl (antitone_cut' _ (sub_le_sub le_rfl (m.anti h)))

variable {μ : ℝ} {y : X}

theorem mask_zero (hy : InCap (μ - m.T) 0 y) (M : Obj X) :
    m.mask μ y M 0 = ⊤ := by
  rw [mask, time_zero, anchor_le_iff'.mp hy.1, sup_top_eq]

theorem mask_last (hμ : 0 < μ) (hy : InCap (μ - m.T) 0 y) (M : Obj X) :
    m.mask μ y M (.last _) = M := by
  rw [mask, time_last, sub_zero, le_anchor_iff'.mp hy.2 _ hμ, sup_bot_eq]

/-- First time moment with offset `μ` of the mask increments, paying rounding
by one mesh step. -/
theorem mask_moment (hμ : 0 < μ) (hy : InCap (μ - m.T) 0 y) (M : Obj X) :
    ∑ i : Fin m.grid.n, (m.time i.castSucc - μ) *
      (len (m.mask μ y M i.castSucc) - len (m.mask μ y M i.succ)) ≤
      pair y (ind M) - len y + d * rate X := by
  let f : Fin m.grid.n → Obj X := fun i => cut y (μ - m.time i.succ)
  let r := m.grid.round (shift y (-μ))
  have dat : m.Data r f := by
    refine ⟨m.grid.supports_round _, fun i => ?_⟩
    dsimp only [r, f]
    rw [m.grid.cut_round, cut_shift, m.score]
    congr 1; ring
  let g (i : Fin (m.grid.n+1)) :=
    (m.time i - μ) * (len (m.mask μ y M i) - len M)
  have step (i : Fin m.grid.n) :
      (m.time i.castSucc - μ) *
        (len (m.mask μ y M i.castSucc) - len (m.mask μ y M i.succ)) =
      (g i.castSucc - g i.succ) - d * (len (f i) - len (f i ⊓ M)) := by
    rw [show len (f i) - len (f i ⊓ M) = len (m.mask μ y M i.succ) - len M by
      rw [← gap, gap_eq_sup, sup_comm]; rfl]
    dsimp only [g]
    rw [m.step i]
    ring
  simp_rw [step]
  rw [Finset.sum_sub_distrib, sum_steps', ← Finset.mul_sum, Finset.sum_sub_distrib]
  dsimp only [g]
  rw [m.mask_zero hy, m.mask_last hμ hy, time_zero, len_top, CutTheory.total_obj]
  have h₁ : r ≤ shift y (-μ) := by
    apply m.grid.round_le
    rw [anchor_le_iff', cut_shift, m.lo, show -m.T - -μ = μ - m.T by ring]
    exact anchor_le_iff'.mp hy.1
  have h₂ : shift y (-μ) ≤ shift r d := by
    have up : shift y (-μ) ≤ anchor m.grid.hi := by
      rw [m.hi, shift_le_iff, shift_anchor, zero_add, neg_neg]
      exact hy.2.trans (anchor_mono hμ.le)
    exact (m.grid.le_shift_round up).trans
      (shift_le_shift le_rfl (m.grid.mesh_le m.pos.le fun i => (m.jump i).le))
  have hn : 0 ≤ (ind M : X) := by
    refine le_iff_cut.mpr fun t => ?_
    rw [cut_zero, cut_ind]
    split_ifs <;> simp
  have hp := pair_mono_left h₁ hn
  have hl := len_mono h₂
  rw [pair_shift_left, len_ind', dat.pair_eq] at hp
  rw [len_shift, len_shift, dat.len_eq] at hl
  linarith only [hp, hl]

end Mesh
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

open Stage Stage.Obj

variable {C : Stage} {n : ℕ}

/-- A scan from sections onto a single digit, with slot evaluation. -/
structure Scan (S D : C.Obj) (B : Fin (n+1) → C.Obj) where
  ev (i) : Stage.Obj.Hom (B i) S
  digit (i : Fin n) : Stage.Obj.Hom (B i.castSucc) D
  insert (i : Fin n) : Stage.Obj.Hom (B i.succ) (B i.castSucc)
  inj (i) : Function.Injective (insert i)
  ker (i) : (digit i).ker = (insert i).range
  start : (B (.last _)).vol = 0

namespace Scan

variable {S D : C.Obj} {B : Fin (n+1) → C.Obj} (A : Scan S D B)

/-- The cut on the digit for gap `i`, for mask `M`. -/
def out (i : Fin n) (M : S.Cut) : D.Cut :=
  (A.digit i).map ((A.ev i.castSucc).comap M)

theorem out_mono (i : Fin n) : Monotone (A.out i) :=
  (A.digit i).map_mono.comp (A.ev i.castSucc).comap_mono

/-- The mask condition persists and reflects along insertions.
This holds when our prime-power digits act invertibly on the slot
and the mask is stable. -/
def Stable (M : S.Cut) : Prop :=
  ∀ i : Fin n,
    (A.insert i).comap ((A.ev i.castSucc).comap M) = (A.ev i.succ).comap M

variable {A} in
theorem Stable.inf {M N} (hM : A.Stable M) (hN : A.Stable N) :
    A.Stable (M ⊓ N) := by
  intro i
  simp only [Hom.comap_inf, hM i, hN i]

include A in
theorem len_start (U : (B (.last _)).Cut) : len U = 0 :=
  le_antisymm (U.len_le_vol.trans A.start.le) U.len_nonneg

theorem ker_inf (i : Fin n) (U : (B i.castSucc).Cut) :
    U ⊓ (A.digit i).ker = (A.insert i).map ((A.insert i).comap U) := by
  rw [A.ker, Hom.map_comap, inf_comm]

theorem len_digit (i : Fin n) (U : (B i.castSucc).Cut) :
    len ((A.digit i).map U) = len U - len ((A.insert i).comap U) := by
  rw [Hom.len_map, gap, A.ker_inf, Hom.len_map_of_injective (A.inj i)]

/-- Lower bound for the overlap with a test. -/
theorem test (M : S.Cut) (hM : A.Stable M) (f : Fin n → D.Cut)
    (hf : ∀ i, A.out i M ≤ f i)
    (Y : ∀ i, (B i).Cut)
    (hY : ∀ i, (A.insert i).comap (Y i.castSucc) ≤ Y i.succ)
    (Z : D.Cut) (hZ : ∀ i, (A.digit i).map (Y i.castSucc) ≤ Z)
    (W : S.Cut) (hW : (A.ev 0).map (Y 0) ≤ W) :
    len (Y 0) - gap W M ≤ ∑ i, len (f i ⊓ Z) := by
  let X (i) := Y i ⊓ (A.ev i).comap M
  calc
    _ ≤ len (X 0) := by
      have h : gap (Y 0) ((A.ev 0).comap M) ≤ gap W M := by
        rw [← Hom.gap_map]
        exact gap_mono_left hW _
      rwa [sub_le_comm]
    _ = ∑ i : Fin n, (len (X i.castSucc) - len (X i.succ)) := by
      rw [sum_steps' (fun j => len (X j)), A.len_start, sub_zero]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have h : (A.digit i).map (X i.castSucc) ≤ f i ⊓ Z :=
        le_inf (((A.digit i).map_mono inf_le_right).trans (hf i))
          (((A.digit i).map_mono inf_le_left).trans (hZ i))
      refine le_trans ?_ (len_mono h)
      rw [A.len_digit]
      apply sub_le_sub le_rfl
      apply len_mono
      dsimp only [X]
      rw [Hom.comap_inf, hM i]
      exact inf_le_inf (hY i) le_rfl

/-- Ideal output length for a mask. -/
def ideal (_A : Scan S D B) (M : S.Cut) : ℝ :=
  (B 0).vol - (S.vol - len M)

theorem ideal_le {M : S.Cut} (hM : A.Stable M) :
    A.ideal M ≤ ∑ i, len (A.out i M) := by
  simpa only [ideal, gap, top_inf_eq, inf_top_eq, Stage.Obj.len_top] using
    A.test M hM (fun i => A.out i M) (fun _ => le_rfl) (fun _ => ⊤)
      (fun _ => le_top) ⊤ (fun _ => le_top) ⊤ le_top

/-- Output cut for a mask schedule (use mask as of the earlier time). -/
def output (m : Fin (n+1) → S.Cut) (i : Fin n) : D.Cut :=
  A.out i (m i.succ)

/-- Defect of hitting each mask increment in its time. -/
def defect (m : Fin (n+1) → S.Cut) (i : Fin n) : ℝ :=
  gap (m i.castSucc)
    ((A.ev i.castSucc).map ((A.ev i.castSucc).comap (m i.castSucc)) ⊔ m i.succ)

theorem sum_output {m : Fin (n+1) → S.Cut} (ha : Antitone m)
    (hs : ∀ j, A.Stable (m j)) (h₀ : m 0 = ⊤) :
    ∑ i, len (A.output m i) = A.ideal (m (.last _)) + ∑ i, A.defect m i := by
  let p (j) := len ((A.ev j).comap (m j)) - len (m j)
  have step (i : Fin n) :
      len (A.output m i) = (p i.castSucc - p i.succ) + A.defect m i := by
    rw [output, out, A.len_digit, hs _ i]
    have hm : m i.succ ≤ m i.castSucc := ha Fin.castSucc_lt_succ.le
    rw [defect, gap, inf_eq_right.mpr (sup_le ((A.ev i.castSucc).gc _ _ |>.mpr le_rfl) hm)]
    have h := (A.ev i.castSucc).gap_map ((A.ev i.castSucc).comap (m i.castSucc)) (m i.succ)
    rw [gap_eq_sup, gap, inf_eq_right.mpr ((A.ev i.castSucc).comap_mono hm)] at h
    dsimp only [p]
    linarith only [h]
  simp_rw [step]
  rw [Finset.sum_add_distrib, sum_steps']
  dsimp only [p, ideal]
  rw [h₀, Hom.comap_top, A.len_start, Stage.Obj.len_top, Stage.Obj.len_top]
  ring

/-! ## Penalty

In the special scan, we compare reduced outputs `f` to `out` cuts. For this
we use proximity evidence from digit projection. The penalty here is an
intrinsic version measuring only the discrepancy needed.
-/

def penalty (M : S.Cut) (f : Fin n → D.Cut) : ℝ :=
  2 * ∑ i, gap (A.out i M) (f i)

theorem penalty_nonneg (M f) : 0 ≤ A.penalty M f :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => gap_nonneg ..)

theorem penalty_le {m : Fin (n+1) → S.Cut} (ha : Antitone m)
    (hs : ∀ j, A.Stable (m j)) (h₀ : m 0 = ⊤)
    (f : Fin n → D.Cut) (hl : ∑ i, len (f i) = A.ideal (m (.last _))) :
    A.penalty (m (.last _)) f / 2 ≤ ∑ i, gap (f i) (A.output m i) + ∑ i, A.defect m i := by
  rw [penalty, mul_div_cancel_left₀ _ two_ne_zero]
  calc
    _ ≤ ∑ i, gap (A.output m i) (f i) := Finset.sum_le_sum fun i _ =>
      gap_mono_left (A.out_mono i (ha (Fin.le_last _))) _
    _ = _ := by
      simp_rw [gap, Finset.sum_sub_distrib, A.sum_output ha hs h₀, hl]
      simp_rw [inf_comm (f _) (A.output m _)]
      ring

theorem compare [C.Full] {M N : S.Cut} {f g : Fin n → D.Cut}
    (hM : A.Stable M) (hN : A.Stable N)
    (hf : ∑ i, len (f i) = A.ideal M)
    (hg : ∑ i, len (g i) = A.ideal N) :
    ∑ i, dist (f i) (g i) ≤ dist M N + A.penalty M f + A.penalty N g := by
  have key (x y : D.Cut) : dist x y = 2 * gap x y + len y - len x := by
    rw [dist_eq_d1, d1_eq, gap, gap, inf_comm]
    ring
  let z (i) := A.out i (M ⊓ N)
  calc
    _ ≤ ∑ i, ((2 * gap (A.out i M) (f i) + len (f i) - len (z i)) +
        (2 * gap (A.out i N) (g i) + len (g i) - len (z i))) := by
      apply Finset.sum_le_sum
      intro i _
      refine (dist_triangle _ (z i) _).trans ?_
      rw [dist_comm (f i), key, key (z i) (g i)]
      gcongr
      · exact gap_mono_left (A.out_mono i inf_le_left) _
      · exact gap_mono_left (A.out_mono i inf_le_right) _
    _ ≤ _ := by
      have h : A.ideal (M ⊓ N) ≤ ∑ i, len (z i) := A.ideal_le (hM.inf hN)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, hg]
      rw [dist_eq_d1, d1_eq, gap, gap, inf_comm N]
      unfold ideal at h ⊢
      unfold penalty
      linarith only [h]

end Scan
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

open Conjectures.Bsd.ShowCurtain

namespace Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom
open Function
variable {C : Stage} {X Y : C.Obj} {f : Stage.Obj.Hom X Y}

theorem gap_map_eq (hf : Injective f) (U V : X.Cut) :
    gap (f.map U) (f.map V) = gap U V := by rw [gap_map, comap_map_of_injective hf]

theorem map_comap_eq {X' Y' : C.Obj} {a : Stage.Obj.Hom X X'} {b : Stage.Obj.Hom Y Y'}
    {g : Stage.Obj.Hom X' Y'} (ha : Surjective a) (hb : Injective b)
    (h : g.comp a = b.comp f) (V : Y.Cut) :
    a.map (f.comap V) = g.comap (b.map V) := by
  conv => rhs; rw [← map_comap_of_surjective ha (g.comap _)]
  rw [← comp_comap, h, comp_comap, comap_map_of_injective hb]

theorem surjective_of_injective [C.Full] (hf : Injective f) (h : X.vol = Y.vol) :
    Surjective f := by
  refine range_eq_top.mp (eq_of_len_eq le_top ?_)
  rw [← map_top, len_map_of_injective hf]
  exact h

end Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom

namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
open Stage Stage.Obj Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B C D : W.Bundle}

abbrev Integral.barArrow {f} (hf : A.Integral B f) (v d) :=
  (hf.specialize v).bar d

variable {v : V}

theorem Spec.bar_square {f f' g g' t t' u u'}
    (hf : A.Spec B f v t) (hg : B.Spec D g v u)
    (hf' : A.Spec C f' v t') (hg' : C.Spec D g' v u')
    (h : g.comp f = g'.comp f') (d) :
    (hg.bar d).comp (hf.bar d) = (hg'.bar d).comp (hf'.bar d) := by
  have k : u.comp t = u'.comp t' := (hg.comp hf).unique (by rw [h]; exact hg'.comp hf')
  refine Hom.ext fun z => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ z
  change hg.bar d (hf.bar d ((A.base v).cls _ x)) =
    hg'.bar d (hf'.bar d ((A.base v).cls _ x))
  rw [wc_bar_cls hf d x, wc_bar_cls hf' d x, wc_bar_cls hg d ⟨t x, hf.sends x.2⟩,
    wc_bar_cls hg' d ⟨t' x, hf'.sends x.2⟩]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun k x.val))

theorem Integral.barArrow_square {f f' g g'}
    (hf : A.Integral B f) (hg : B.Integral D g)
    (hf' : A.Integral C f') (hg' : C.Integral D g')
    (h : g.comp f = g'.comp f') (v d) :
    (hg.barArrow v d).comp (hf.barArrow v d) = (hg'.barArrow v d).comp (hf'.barArrow v d) :=
  Spec.bar_square _ _ _ _ h _

variable {d : ℝ}

theorem Integral.barArrow_endo {f} (hf : A.Integral A f) (hi : Injective f) (v) (hd : 0 ≤ d) :
    Bijective (hf.barArrow v d) ∧
    ∀ X, (hf.barArrow v d).map (A.trace v d X) = A.trace v d (f.map X) := by

  -- Apply the rebate at (top, bottom). Both generic degrees cancel,
  -- so the specialization has zero kernel, including at width zero.
  let p := hf.specialize v
  have hr : f.range = ⊤ := Hom.range_eq_top.mpr (Hom.surjective_of_injective hi rfl)
  have t := wc_fee_test hf p ⊤ ⊥ d
  rw [top_inf_eq, Hom.comap_bot, Hom.ker_eq_bot.mpr hi, Hom.map_top, hr, sup_bot_eq,
    A.deg_bot, A.deg_top', WithBot.coe_zero, zero_add, add_zero,
    ← WithBot.coe_add, WithBot.coe_le_coe] at t
  have t' : wt v * p.defect ⊤ ⊥ d ≤ 0 := by linarith only [t]
  have h0 := le_antisymm (nonpos_of_mul_nonpos_right t' (W.pos v))
    (wc_defect_nonneg p ⊤ ⊥ d)
  have hk := (wc_exact_of_zero p ⊤ ⊥ hd h0).1
  rw [top_inf_eq, Hom.comap_bot, Hom.ker_eq_bot.mpr hi, A.trace_bot, A.trace_top,
    top_inf_eq, Hom.comap_bot] at hk
  have inj : Injective (p.bar d) := Hom.ker_eq_bot.mp hk.symm
  refine ⟨⟨inj, Hom.surjective_of_injective inj rfl⟩, fun X => ?_⟩
  apply eq_of_len_eq (p.bar_map_le d le_rfl)
  rw [Hom.len_map_of_injective inj, A.len_trace _ hd, A.len_trace _ hd,
      Hom.len_map_of_injective hi]

theorem Integral.barArrow_ker {f} (hf : A.Integral B f)
    (ha : A.Semistable) (hb : B.Semistable) (v) (hd : 0 ≤ d) :
    (hf.barArrow v d).ker = A.trace v d f.ker := by
  exact (wc_trace_ker ha hb hf (hf.specialize v) hd).symm

theorem Integral.barArrow_range {f} (hf : A.Integral B f)
    (ha : A.Semistable) (hb : B.Semistable) (v) (hd : 0 ≤ d) :
    (hf.barArrow v d).range = B.trace v d f.range := by
  exact (wc_trace_range ha hb hf (hf.specialize v) hd).symm

end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open WC Stage Stage.Obj

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}

structure Sweep (S : W.Face) (D : W.Bundle) (B : Fin (n+1) → W.Bundle)
    extends Scan S.obj D.obj (fun j => (B j).obj) where
  coat : Fin (n+1) → W.Coat S
  neutral (j) : (B j).Semistable
  neutral_target : D.Semistable
  integral_ev (j) : (B j).Integral (coat j).bundle (ev j)
  integral_insert (i : Fin n) : (B i.succ).Integral (B i.castSucc) (insert i)
  integral_digit (i : Fin n) : (B i.castSucc).Integral D (digit i)

namespace Sweep
variable {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

abbrev slot (j) := (A.coat j).bundle

def balance (m : Fin (n+1) → S.obj.Cut) : ℝ :=
  ∑ i : Fin n, ((A.slot i.castSucc).price (m i.castSucc) - (A.slot i.castSucc).price (m i.succ))

structure Schedule (M : S.obj.Cut) (m : Fin (n+1) → S.obj.Cut) : Prop where
  anti : Antitone m
  zero : m 0 = ⊤
  last : m (.last _) = M
  stable (j) : A.Stable (m j)
  good (j k) : (A.slot j).Good (m k)
  hit (i : Fin n) :
    (A.ev i.castSucc).map ((A.ev i.castSucc).comap (m i.castSucc)) ⊔ m i.succ = m i.castSucc

namespace Schedule

variable {A} {M : S.obj.Cut} {m : Fin (n+1) → S.obj.Cut} (h : A.Schedule M m)
include h

theorem sum_len_output : ∑ i, len (A.output m i) = A.ideal M := by
  simp [A.sum_output h.anti h.stable h.zero, h.last, Scan.defect, h.hit, gap]

variable [W.Sound]

theorem good_pre (j k) : (B j).Good ((A.ev j).comap (m k)) :=
  (A.integral_ev j).rational'.comap' (h.good j k)

theorem good_output (i : Fin n) : D.Good (A.output m i) :=
  (A.integral_digit i).rational'.map' (h.good_pre i.castSucc i.succ)

end Schedule

/-! ## Specialization to a bar -/

variable [W.Sound]

def bar (v) {d} (hd : 0 ≤ d) :
    Scan (S.bar v d) (D.bar v d) (fun j => (B j).bar v d) where
  ev j := (A.integral_ev j).barArrow v d
  digit i := (A.integral_digit i).barArrow v d
  insert i := (A.integral_insert i).barArrow v d
  inj i := by
    rw [← Hom.ker_eq_bot,
      (A.integral_insert i).barArrow_ker (A.neutral _) (A.neutral _) v hd,
      Hom.ker_eq_bot.mpr (A.inj i), (B i.succ).trace_bot]
  ker i := by
    rw [(A.integral_digit i).barArrow_ker (A.neutral _) A.neutral_target v hd,
      (A.integral_insert i).barArrow_range (A.neutral _) (A.neutral _) v hd, A.ker]
  start := by
    let j := Fin.last n
    have h := (B j).len_trace v hd ⊤
    rw [(B j).trace_top, Stage.Obj.len_top, Stage.Obj.len_top, A.start, zero_mul] at h
    exact h

def charge (M : S.obj.Cut) (m : Fin (n+1) → S.obj.Cut) (v : V) {d : ℝ} (hd : 0 ≤ d) : ℝ :=
  (A.bar v hd).penalty (S.trace v d M) (fun i => D.trace v d (A.output m i))

theorem charge_nonneg (M m v) {d} (hd : 0 ≤ d) : 0 ≤ A.charge M m v hd :=
  Scan.penalty_nonneg ..

namespace Schedule
variable {A} {M : S.obj.Cut} {m : Fin (n+1) → S.obj.Cut}

theorem sum_len_trace (h : A.Schedule M m) (v) {d} (hd : 0 ≤ d) :
    ∑ i, len (D.trace v d (A.output m i)) = (A.bar v hd).ideal (S.trace v d M) := by
  simp_rw [D.len_trace v hd, ← Finset.sum_mul, h.sum_len_output]
  rw [Scan.ideal, Scan.ideal]
  have aux (E : W.Bundle) : (E.bar v d).vol = E.obj.vol * d := by
    simpa only [E.trace_top, Stage.Obj.len_top] using E.len_trace v hd ⊤
  rw [aux (B 0), show (S.bar v d).vol = S.obj.vol * d from aux (A.slot 0),
    show len (S.trace v d M) = len M * d from (A.slot 0).len_trace v hd M]
  ring

end Schedule
end Sweep
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Sweep
open WC Stage Stage.Obj Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}
    {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

structure Symmetry (s : Stage.Obj.Hom (S.obj) (S.obj)) (p : Stage.Obj.Hom (D.obj) (D.obj))
    (b : ∀ j, Stage.Obj.Hom ((B j).obj) ((B j).obj)) : Prop where
  inj_s : Injective s
  inj_p : Injective p
  inj_b : ∀ j, Injective (b j)
  slot (j) : (A.slot j).Integral (A.slot j) s
  digit : D.Integral D p
  sections (j) : (B j).Integral (B j) (b j)
  ev_comm (j) : (A.ev j).comp (b j) = s.comp (A.ev j)
  digit_comm (i : Fin n) : (A.digit i).comp (b i.castSucc) = p.comp (A.digit i)

namespace Symmetry
variable {A} [W.Sound] {s p b} (h : A.Symmetry s p b)
    (v : V) {d : ℝ} (hd : 0 ≤ d)
include h hd

theorem out (M) (i : Fin n) :
    (A.bar v hd).out i (S.trace v d (s.map M)) =
    (h.digit.barArrow v d).map ((A.bar v hd).out i (S.trace v d M)) := by
  let j := i.castSucc
  let σ : Stage.Obj.Hom (S.bar v d) (S.bar v d) := (h.slot j).barArrow v d
  let β := (h.sections j).barArrow v d
  have e : σ.map (S.trace v d M) = S.trace v d (s.map M) :=
    ((h.slot j).barArrow_endo h.inj_s v hd).2 M
  have is : Injective σ := ((h.slot j).barArrow_endo h.inj_s v hd).1.1
  have sb : Surjective β := ((h.sections j).barArrow_endo (h.inj_b j) v hd).1.2
  have ev : ((A.bar v hd).ev i.castSucc).comp β = σ.comp ((A.bar v hd).ev i.castSucc) :=
    (h.sections j).barArrow_square (A.integral_ev j) (A.integral_ev j) (h.slot j)
      (h.ev_comm j) v d
  have ep : ((A.bar v hd).digit i).comp β =
      (h.digit.barArrow v d).comp ((A.bar v hd).digit i) :=
    (h.sections j).barArrow_square (A.integral_digit i) (A.integral_digit i) h.digit
      (h.digit_comm i) v d
  rw [← e, Scan.out, ← Hom.map_comap_eq sb is ev, ← Hom.comp_map, ep, Hom.comp_map]
  rfl

/-- Discrepancy of outputs on a bar, with a symmetry. The charges are unchanged. -/
theorem comparison {M N m k}
    (hm : A.Schedule M m) (hk : A.Schedule N k)
    (hM : (A.bar v hd).Stable (S.trace v d (s.map M)))
    (hN : (A.bar v hd).Stable (S.trace v d N)) :
    ∑ i, dist (D.trace v d (p.map (A.output m i))) (D.trace v d (A.output k i)) ≤
      dist (S.trace v d (s.map M)) (S.trace v d N) +
        A.charge M m v hd + A.charge N k v hd := by
  have hs : len (S.trace v d (s.map M)) = len (S.trace v d M) := by
    have el X : len (S.trace v d X) = len X * d := (A.slot 0).len_trace v hd X
    rw [el, el, Hom.len_map_of_injective h.inj_s]
  obtain ⟨⟨hi,_⟩,ep⟩ := h.digit.barArrow_endo h.inj_p v hd
  let f i := D.trace v d (p.map (A.output m i))
  have hf : (∑ i, len (f i)) = (A.bar v hd).ideal (S.trace v d (s.map M)) := by
    simp only [f, ← ep, Hom.len_map_of_injective hi, hm.sum_len_trace v hd]
    rw [Scan.ideal, Scan.ideal, hs]
  have pen : (A.bar v hd).penalty (S.trace v d (s.map M)) f = A.charge M m v hd := by
    simp only [Scan.penalty, f, charge, ← ep, h.out v hd M, Hom.gap_map_eq hi]
  rw [← pen]
  exact (A.bar v hd).compare hM hN hf (hk.sum_len_trace v hd)

end Symmetry
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Sweep

namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
open Stage Stage.Obj
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}

theorem Integral.rebate_shortfall (hf : A.Integral B f)
    {X Y} (hx : A.Good X) (hy : B.Good Y)
    (s : Finset V) (d : ℝ) {P : ∀ v, (B.bar v d).Cut}
    (hp : ∀ v, (hf.barArrow v d).map (A.trace v d X) ⊔ B.trace v d Y ≤ P v) :
    A.price X + B.price Y +
      ∑ v ∈ s, wt v * gap (B.trace v d (f.map X ⊔ Y)) (P v) ≤
      A.price (X ⊓ f.comap Y) + B.price (f.map X ⊔ Y) := by
  obtain ⟨hc,hp'⟩ := hf.rational'.grade' hx hy
  have h := hf.rebate X Y s (fun v => gap (B.trace v d (f.map X ⊔ Y)) (P v))
    (fun v _ => ⟨_,d,hf.specialize v,by
      refine (gap_anti_right _ (hp v)).trans_eq ?_
      exact gap_of_ge (wc_pass_le (hf.specialize v) X Y d)⟩)
  rwa [hx.price, hy.price, hc.price, hp'.price, WithBot.coe_zero, add_zero,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h

theorem Integral.trace_pre_le (hf : A.Integral B f) (v d Y) :
    A.trace v d (f.comap Y) ≤ (hf.barArrow v d).comap (B.trace v d Y) := by
  rw [← Hom.gc]
  exact (hf.specialize v).bar_map_le d ((f.gc ..).mpr le_rfl)

end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B : W.Bundle}
    {f : Stage.Obj.Hom A.obj B.obj}

end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Sweep
open WC Stage Stage.Obj Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}
    {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

variable [W.Sound]

private theorem price_insert (i : Fin n) (X) :
    (B i.castSucc).price ((A.insert i).map X) = (B i.succ).price X := by
  have h := (A.integral_insert i).map_eq_of_mass (A.inj i)
    ((A.neutral i.castSucc).le _ |>.trans_eq (A.neutral i.succ).top.symm) X
  rw [Bundle.price, Bundle.price, h]

noncomputable section

variable (m : Fin (n+1) → S.obj.Cut)

private def shortfall (v : V) {d : ℝ} (hd : 0 ≤ d) (i : Fin n) :=
  gap (D.trace v d (A.output m i)) ((A.bar v hd).output (S.trace v d ∘ m) i)

private def miss (v : V) {d : ℝ} (hd : 0 ≤ d) :=
  (A.bar v hd).defect (S.trace v d ∘ m)

private def costPre (j k : Fin (n+1)) :=
  (B j).price ((A.ev j).comap (m k))

namespace Schedule
variable {A m} {M} (h : A.Schedule M m)
include h
variable (s : Finset V) {d : ℝ} (hd : 0 ≤ d)

private theorem shortfall_step (i : Fin n) :
    A.costPre m i.castSucc i.succ + ∑ v ∈ s, wt v * A.shortfall m v hd i ≤
      A.costPre m i.succ i.succ + D.price (A.output m i) := by
  have p := (A.integral_digit i).rebate_shortfall
    (h.good_pre i.castSucc i.succ) D.good_bot' s d
    (P := fun v => (A.bar v hd).output (S.trace v d ∘ m) i)
    (fun v => by
      rw [D.trace_bot, sup_bot_eq]
      exact ((A.bar v hd).digit i).map_mono ((A.integral_ev _).trace_pre_le ..))
  rw [D.price_bot', add_zero, sup_bot_eq, Hom.comap_bot, A.ker_inf,
    h.stable _ i, A.price_insert] at p
  exact p

private theorem miss_step (i : Fin n) :
    A.costPre m i.castSucc i.castSucc + (A.slot i.castSucc).price (m i.succ) +
        ∑ v ∈ s, wt v * A.miss m v hd i ≤
      A.costPre m i.castSucc i.succ + (A.slot i.castSucc).price (m i.castSucc) := by
  let P (v) :=
    let e := (A.bar v hd).ev i.castSucc
    e.map (e.comap (S.trace v d (m i.castSucc))) ⊔ S.trace v d (m i.succ)
  have p := (A.integral_ev i.castSucc).rebate_shortfall
    (h.good_pre i.castSucc i.castSucc) (h.good i.castSucc i.succ) s d
    (P := P) (fun v => sup_le_sup
      (((A.bar v hd).ev i.castSucc).map_mono ((A.integral_ev _).trace_pre_le ..)) le_rfl)
  have le : (A.ev i.castSucc).comap (m i.succ) ≤ (A.ev i.castSucc).comap (m i.castSucc) :=
    (A.ev i.castSucc).comap_mono (h.anti Fin.castSucc_lt_succ.le)
  erw [h.hit i, inf_eq_right.mpr le] at p
  exact p

private theorem step (i : Fin n) :
    -D.price (A.output m i) + ∑ v ∈ s, wt v * (A.shortfall m v hd i + A.miss m v hd i) ≤
      ((A.slot i.castSucc).price (m i.castSucc) - (A.slot i.castSucc).price (m i.succ)) -
        (A.costPre m i.castSucc i.castSucc - A.costPre m i.succ i.succ) := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  linarith only [h.shortfall_step s hd i, h.miss_step s hd i]

private theorem charge_half (v : V)
    (hs : ∀ j, (A.bar v hd).Stable (S.trace v d (m j))) :
    A.charge M m v hd / 2 ≤ ∑ i, (A.shortfall m v hd i + A.miss m v hd i) := by
  let z := S.trace v d ∘ m
  have hanti : Antitone z := ((A.slot 0).trace_mono v d).comp_antitone h.anti
  have h0 : z 0 = ⊤ := by unfold z; rw [comp_apply, h.zero]; exact (A.slot 0).trace_top v d
  have hl : z (Fin.last _) = S.trace v d M := by unfold z; rw [comp_apply, h.last]
  rw [charge, ← hl, Finset.sum_add_distrib]
  exact (A.bar v hd).penalty_le hanti hs h0 _ (by rw [hl]; exact h.sum_len_trace v hd)

theorem budget (hs : ∀ v ∈ s, ∀ j, (A.bar v hd).Stable (S.trace v d (m j))) :
    (∑ i, -D.price (A.output m i)) + ∑ v ∈ s, wt v * (A.charge M m v hd / 2) ≤ A.balance m := by
  have hz : A.costPre m 0 0 = 0 := by
    rw [costPre, h.zero, Hom.comap_top]
    exact (A.neutral 0).mass_zero
  have hl : A.costPre m (.last _) (.last _) ≤ 0 := by
    rw [costPre, ← WithBot.coe_le_coe, WithBot.coe_zero, ← (h.good_pre _ _).price]
    exact (A.neutral _).le _
  refine (add_le_add le_rfl (Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (h.charge_half hd v (hs v hv)) (W.pos v).le)).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i _ => h.step s hd i).trans ?_
  rw [Finset.sum_sub_distrib, sum_steps' (fun j => A.costPre m j j), hz]
  exact sub_le_self _ (sub_nonneg.mpr hl)

end Schedule
end
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Sweep
