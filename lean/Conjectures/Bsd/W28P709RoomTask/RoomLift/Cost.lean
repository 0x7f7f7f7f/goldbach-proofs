import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.S3_47_RoomFixed_03_Directed
import Conjectures.Bsd.W28P709RoomTask.RoomLift.EnergySavings

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM C09, effective widths, profile costs and packet exhaustion. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

/- C09/Volume/Basic -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology Classical

variable {ι κ : Type} {G : QGroup} {a : ℕ}

namespace Edges

variable (B : Edges ι Packet) (G : QGroup)

@[simp] lemma profile_apply (i j : ι) : B.profile G i j = (B i j).profile G := rfl

lemma profile_lsc : (B.profile G).Lsc := fun i j => Packet.lsc_profile _ (B i j)

@[simp] lemma profile_zero : (0 : Edges ι Packet).profile G = 0 := by
  apply ext; simp

@[simp] lemma profile_add (C : Edges ι Packet) :
    (B+C).profile G = B.profile G + C.profile G := by
  apply ext; simp

@[simp] lemma profile_erase (i : ι) :
    (B.erase i).profile G = (B.profile G).erase i := rfl

@[simp] lemma profile_submatrix (f : κ → ι) :
    (B.submatrix f).profile G = (B.profile G).submatrix f := rfl

@[simp] lemma profile_single (i j : ι) (p : Packet) :
    (single i j p).profile G = single i j (p.profile G) := by
  apply ext; intro a b
  simp only [profile_apply, single_apply]
  split_ifs <;> simp

lemma profile_block (C : Edges κ Packet) (g : ι → κ → Packet) :
    (B.block C g).profile G =
      (B.profile G).block (C.profile G) (fun i j => (g i j).profile G) := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma profile_block_zero (C : Edges κ Packet) :
    (B.block C 0).profile G = (B.profile G).block (C.profile G) 0 := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma profile_aug (p : ι → Packet) :
    (B.aug p).profile G = (B.profile G).aug (fun i => (p i).profile G) := by
  apply ext; rintro (_|_) (_|_) <;> simp

@[simp] lemma rescale_apply (r : ι → ℝ) (i j : ι) :
    B.rescale r i j = (B i j).biscale (r i) (r j) := rfl

@[simp] lemma rescale_zero (r : ι → ℝ) : (0 : Edges ι Packet).rescale r = 0 := by
  apply ext; simp

@[simp] lemma rescale_add (C : Edges ι Packet) (r : ι → ℝ) :
    (B+C).rescale r = B.rescale r + C.rescale r := by
  apply ext; simp

@[simp] lemma rescale_zero' : B.rescale 0 = B := by apply ext; simp

@[simp] lemma rescale_rescale (r s : ι → ℝ) :
    (B.rescale r).rescale s = B.rescale (r+s) := by
  apply ext; simp [Packet.biscale_add_add]

@[simp] lemma rescale_aug (p : ι → Packet) (r : ι → ℝ) (s : ℝ) :
    (B.aug p).rescale (vaug r s) =
      (B.rescale r).aug (fun i => (p i).biscale (r i) s) := by
  apply ext; rintro (_|_) (_|_) <;> simp [Packet.star_biscale]

@[simp] lemma fee_rescale [Finite ι] (r : ι → ℝ) (i : ι) :
    (B.rescale r).fee i = Real.exp (r i) * B.fee i := by
  let := Fintype.ofFinite ι
  simp [fee_eq, Finset.mul_sum]

variable {G}

/-- Lower semicontinuity under relabeling or restriction. -/
lemma Lsc.submatrix {E : Edges ι (Profile G)} (h : E.Lsc) (f : κ → ι) :
    (E.submatrix f).Lsc := fun _ _ => h _ _

lemma Lsc.erase {E : Edges ι (Profile G)} (h : E.Lsc) (i : ι) :
    (E.erase i).Lsc := h.submatrix _

end Edges

namespace Sky

variable (S : Sky G a)

def p (q : Packet) := Real.sqrt ↑a * ‖q.q‖ + Real.sqrt S.C * q.δ

lemma p_nonneg (q : Packet) : 0 ≤ S.p q := by
  have := q.δ_nonneg
  unfold p; positivity

@[simp] lemma p_zero : S.p 0 = 0 := by simp [p]

@[simp] lemma p_star (q : Packet) : S.p (star q) = S.p q := by simp [p]

variable [S.Basic]
include S

lemma full : G.Full := Basic.full' (S := S)
lemma pos : 0 < a := Basic.pos' (S := S)
lemma C_nonneg : 0 ≤ S.C := Basic.C_nonneg' (S := S)

lemma energy_est (q : Packet) {t : ℝ} (ht : 0 < t) :
    S.energy q t - a * ‖q.q‖ ^ 2 ∈ Set.Icc 0 (S.C * q.δ ^ 2) :=
  Basic.energy_est q ht

lemma energy_nonneg (q : Packet) {t : ℝ} (ht : 0 < t) : 0 ≤ S.energy q t :=
  (show 0 ≤ (a:ℝ) * ‖q.q‖ ^ 2 by positivity).trans (sub_nonneg.mp (S.energy_est q ht).1)

lemma energy_le (q : Packet) {t : ℝ} (ht : 0 < t) : S.energy q t ≤ S.p q ^ 2 := by
  have h := (S.energy_est q ht).2
  have := q.δ_nonneg
  unfold p
  rw [add_sq, mul_pow, mul_pow (Real.sqrt S.C), Real.sq_sqrt S.C_nonneg,
    Real.sq_sqrt (Nat.cast_nonneg a)]
  have h' : 0 ≤ 2 * (Real.sqrt (a:ℝ) * ‖q.q‖) * (Real.sqrt S.C * q.δ) := by positivity
  linarith

lemma price_zero {w : ℝ} (hw : 0 < w) : S.price w 0 = 0 := by
  have h := S.energy_est 0 hw
  simpa [energy] using h

lemma regular_zero : S.regular 0 := by
  simpa using Basic.regular_profile (S := S) 0

lemma regular_atOne (x : ι) {P} (h : S.regular P) (j : ι) :
    S.regular (atOne x P j) := by
  by_cases e : j = x <;> simp [e, h, S.regular_zero]

lemma lsc_of_regular {E : Edges ι (Profile G)} (h : E.All S.regular) :
    E.Lsc := fun i j => Basic.regular_lsc (h i j)

lemma profile_regular (B : Edges ι Packet) :
    (B.profile G).All S.regular := fun _ _ => Basic.regular_profile _

lemma vol_nonneg [Finite ι] (E : Edges ι (Profile G)) (k : ι → ℝ) :
    0 ≤ S.vol E k := Basic.nonneg E k

section

variable [Finite ι] {E : Edges ι (Profile G)}

lemma vol_budget (h : E.Lsc) (k : ι → ℝ) : S.vol E k ≤ budget k := by
  let := Fintype.ofFinite ι
  exact (Basic.bound h k).trans (le_budget k)

lemma vol_vanish (h : E.Lsc) {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) : S.vol E k = 0 := by
  let := Fintype.ofFinite ι
  refine le_antisymm ((Basic.bound h k).trans ?_) (S.vol_nonneg E k)
  exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hk))

lemma widthFn_vol (h : E.Lsc) : WidthFn (S.vol E) where
  vanish := S.vol_vanish h
  secant k i _ hs :=
    ⟨(Basic.secant h k i hs).1, (Basic.secant h k i hs).2.trans
      (mul_le_mul_of_nonneg_left (S.vol_budget (h.erase i) _) hs)⟩

lemma continuous_vol (h : E.Lsc) : Continuous (S.vol E) := (S.widthFn_vol h).continuous

lemma continuous_raw (h : E.Lsc) : Continuous (S.raw E) :=
  (S.continuous_vol h).comp (continuous_id.sub continuous_const)

lemma raw_nonneg (F : Edges ι (Profile G)) (w : ι → ℝ) : 0 ≤ S.raw F w := S.vol_nonneg _ _

end

section

variable (B : Edges ι Packet)

lemma v_bound [Fintype ι] (k : ι → ℝ) : S.v B k ≤ ∏ i, max (k i) 0 :=
  Basic.bound (B.profile_lsc G) k

lemma v_zero [Fintype ι] (k : ι → ℝ) : S.v 0 k = ∏ i, max (k i) 0 := by
  unfold v; rw [Edges.profile_zero, Basic.zero]

lemma v_scale [Fintype ι] (k r : ι → ℝ) :
    S.v (B.rescale r) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * S.v B k := Basic.scale B k r

lemma widthFn_v [Finite ι] : WidthFn (S.v B) := S.widthFn_vol (B.profile_lsc G)

lemma v_sub_le [Fintype ι] {k l u : ι → ℝ} (hk : k ≤ u) (hl : l ≤ u) :
    |S.v B k - S.v B l| ≤ (∑ i, |k i - l i|) * budget u * Real.exp 1 :=
  (S.widthFn_v B).sub_le hk hl

variable [Finite ι] [Finite κ]

lemma v_nonneg (k : ι → ℝ) : 0 ≤ S.v B k := S.vol_nonneg _ _

lemma v_vanish {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) : S.v B k = 0 :=
  (S.widthFn_v B).vanish hk

lemma v_budget (k : ι → ℝ) : S.v B k ≤ budget k := S.vol_budget (B.profile_lsc G) k

lemma v_mono : Monotone (S.v B) := (S.widthFn_v B).mono

lemma v_secant (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.v B (k + atOne i s) - S.v B k ∈
      Set.Icc 0 (s * S.v (B.erase i) (verase k i)) :=
  Basic.secant (B.profile_lsc G) k i hs

lemma v_secant_sub (k : ι → ℝ) (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    S.v B k - S.v B (k - atOne i s) ∈ Set.Icc 0 (s * S.v (B.erase i) (verase k i)) := by
  have h := S.v_secant B (k - atOne i s) i hs
  rw [sub_add_cancel, sub_eq_add_neg k, ← atOne_neg, verase_add, verase_atOne,
    (add_zero), atOne_neg, ← sub_eq_add_neg k] at h
  exact h

lemma v_convex (k : ι → ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.v B (k + atOne i s)) :=
  Basic.convex (B.profile_lsc G) k i

lemma v_reindex (f : κ ≃ ι) (k : ι → ℝ) :
    S.v (B.submatrix f) (k ∘ f) = S.v B k := Basic.reindex (B.profile_lsc G) f k

lemma v_block (C : Edges κ Packet) (k : ι → ℝ) (l : κ → ℝ) :
    S.v (B.block C 0) (Sum.elim k l) = S.v B k * S.v C l := by
  unfold v; rw [Edges.profile_block_zero, Basic.block (B.profile_lsc G) (C.profile_lsc G)]

lemma v_aug_zero (k : ι → ℝ) (t : ℝ) :
    S.v (B.aug 0) (vaug k t) = S.v B k * max t 0 := by
  change S.v (B.block 0 0) (Sum.elim k (fun _ : Unit => t)) = _
  rw [S.v_block, S.v_zero]
  simp

lemma continuous_v : Continuous (S.v B) := (S.widthFn_v B).continuous

lemma v_sub_tendsto {α : Type*} {L : Filter α} (F : α → Edges ι Packet)
    {k l : α → ι → ℝ} {u : ι → ℝ}
    (hk : Tendsto k L (𝓝 u)) (hl : Tendsto l L (𝓝 u)) :
    Tendsto (fun n => S.v (F n) (k n) - S.v (F n) (l n)) L (𝓝 0) :=
  WidthFn.sub_tendsto (fun n => S.widthFn_v (F n)) hk hl

@[simp] lemma v_erase_aug_inl (k : ι → ℝ) (x : ι) (p : ι → Packet) (t : ℝ) :
    S.v ((B.aug p).erase (.inl x)) (verase (vaug k t) (.inl x)) =
      S.v ((B.erase x).aug (verase p x)) (vaug (verase k x) t) := by
  rw [← S.v_reindex _ (eraseInl x Unit)]
  simp

@[simp] lemma v_erase_aug_inr (k : ι → ℝ) (p : ι → Packet) (t : ℝ) (u : Unit) :
    S.v ((B.aug p).erase (.inr u)) (verase (vaug k t) (.inr u)) = S.v B k :=
  (S.v_reindex _ (eraseProbe ι) _).symm

lemma v_aug_vanish (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : t ≤ 0) :
    S.v (B.aug p) (vaug k t) = 0 := S.v_vanish _ (i := .inr ()) ht

@[simp] lemma v_aug_zero_width (k : ι → ℝ) (p : ι → Packet) :
    S.v (B.aug p) (vaug k 0) = 0 := S.v_aug_vanish B k p le_rfl

lemma v_aug_secant (k : ι → ℝ) (p : ι → Packet) {s t : ℝ} (h : s ≤ t) :
    S.v (B.aug p) (vaug k t) - S.v (B.aug p) (vaug k s) ∈
      Set.Icc 0 ((t-s) * S.v B k) := by
  simpa only [vaug_add_atOne_inr, add_sub_cancel, v_erase_aug_inr] using
    S.v_secant (B.aug p) (vaug k s) (.inr ()) (sub_nonneg.mpr h)

lemma v_aug_le (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.v (B.aug p) (vaug k t) ≤ t * S.v B k := by
  simpa using (S.v_aug_secant B k p ht).2

lemma v_aug_convex (k : ι → ℝ) (p : ι → Packet) :
    ConvexOn ℝ Set.univ (fun t => S.v (B.aug p) (vaug k t)) := by
  simpa using S.v_convex (B.aug p) (vaug k 0) (.inr ())

lemma v_as_aug (k : ι → ℝ) (x : ι) :
    S.v B k = S.v ((B.erase x).aug fun j => B j x) (vaug (verase k x) (k x)) := by
  rw [← S.v_reindex _ (eraseEquiv x), Edges.submatrix_eraseEquiv, comp_eraseEquiv]

variable (k : ι → ℝ) (p : ι → Packet)

@[simp] lemma probeLoss_zero : S.probeLoss B k p 0 = 0 := by simp [probeLoss]

lemma probeLoss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.probeLoss B k p t :=
  sub_nonneg.mpr (S.v_aug_le B k p ht)

lemma probeLoss_mono : Monotone (S.probeLoss B k p) := by
  intro s t h
  unfold probeLoss
  linarith [(S.v_aug_secant B k p h).2]

lemma probeLoss_empty {t : ℝ} (ht : 0 ≤ t) : S.probeLoss B k 0 t = 0 := by
  rw [probeLoss, S.v_aug_zero, max_eq_left ht, mul_comm, sub_self]

lemma probeLoss_vanish {k : ι → ℝ} {i : ι} (hk : k i ≤ 0) (t : ℝ) :
    S.probeLoss B k p t = 0 := by
  have h : vaug k t (.inl i) ≤ 0 := hk
  rw [probeLoss, S.v_vanish B hk, S.v_vanish _ h, mul_zero, sub_self]

end

/-! ### Paying for edge additions by energy -/

variable [S.Layered]

lemma add_single_bound [Finite ι] (B : Edges ι Packet) (x y : ι) (p : Packet) (k : ι → ℝ) :
    S.v B k - S.v (B + Edges.single x y p) k ≤
      2 * S.p p * budget k * Real.exp 1 := by
  have hp := S.p_nonneg p
  have hb := budget_nonneg k
  have h0 : 0 ≤ 2 * S.p p * budget k * Real.exp 1 := by positivity
  by_cases hxy : x = y
  · simpa [hxy] using h0
  by_cases hk : ∀ i, 0 < k i
  case neg =>
    push Not at hk
    obtain ⟨i,hi⟩ := hk
    rw [S.v_vanish _ hi, S.v_vanish _ hi, sub_self]
    exact h0
  let A := B + Edges.single x y p
  have hdel (C : Edges ι Packet) (i : ι) :
      S.v (C.erase i) (verase k i) ≤ budget k * Real.exp 1 :=
    (S.v_budget _ _).trans (budget_verase_le (hk i).le)
  have hcont : Continuous (fun t : ℝ => 2 * t * budget k * Real.exp 1) := by fun_prop
  refine ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi (S.p p))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (htp : S.p p < t)
  have ht := hp.trans_lt htp
  let z := S.energy p t / t
  have hz : 0 ≤ z := div_nonneg (S.energy_nonneg p ht) ht.le
  have hz' : z ≤ t := by
    apply (div_le_iff₀ ht).mpr
    rw [← sq]
    exact (S.energy_le p ht).trans (pow_le_pow_left₀ hp htp.le 2)
  have mid : S.v B (k - atOne x z) ≤ S.v A (k + atOne y t) := by
    apply (div_le_div_iff_of_pos_right (hk y)).mp
    refine (Layered.width B k hxy (hk y) p ht).trans ?_
    exact div_le_div_of_nonneg_left (S.v_nonneg _ _) (hk y) (le_add_of_nonneg_right ht.le)
  have left := (S.v_secant_sub B k x hz).2.trans
    (mul_le_mul hz' (hdel B x) (S.v_nonneg _ _) ht.le)
  have right := (S.v_secant A k y ht.le).2.trans
    (mul_le_mul_of_nonneg_left (hdel A y) ht.le)
  change S.v B k - S.v A k ≤ 2 * t * budget k * Real.exp 1
  linarith only [left, right, mid]

lemma add_bound [Fintype ι] (B A : Edges ι Packet) (k : ι → ℝ) :
    S.v B k - S.v (B+A) k ≤
      (∑ i, ∑ j, S.p (A i j)) * budget k * Real.exp 1 := by
  let f (ij : ι × ι) := Edges.single ij.1 ij.2 (A ij.1 ij.2)
  let p (ij : ι × ι) := S.p (A ij.1 ij.2)
  have step (s : Finset (ι × ι)) :
      S.v B k - S.v (B + ∑ ij ∈ s, f ij) k ≤
      (2 * ∑ ij ∈ s, p ij) * budget k * Real.exp 1 := by
    induction s using Finset.induction with
    | empty => simp
    | @insert ij s h ih =>
      rw [Finset.sum_insert h, Finset.sum_insert h, add_comm (f ij), ← add_assoc,
        (add_comm (p ij)), mul_add, add_mul, add_mul]
      rw [← sub_add_sub_cancel (S.v B k) (S.v (B + ∑ ij ∈ s, f ij) k)]
      exact add_le_add ih (S.add_single_bound _ _ _ _ _)
  let g := Fintype.equivFin ι
  let s := Finset.univ.filter (fun ij : ι × ι => g ij.1 < g ij.2)
  have edges : (∑ ij ∈ s, f ij) = A := by
    refine A.sum_single s fun i j hij => ?_
    simp [s]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (g.injective.ne hij)⟩
  have pswap (i j : ι) : p (j,i) = p (i,j) := by
    change S.p (A j i) = S.p (A i j)
    rw [← A.flip, S.p_star]
  have peq : 2 * (∑ ij ∈ s, p ij) = ∑ ij, p ij := by
    dsimp only [s]
    rw [Finset.sum_filter, two_mul]
    nth_rw 2 [← Equiv.sum_comp (Equiv.prodComm ι ι)
      (fun ij => if g ij.1 < g ij.2 then p ij else 0)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ -
    change (if g i < g j then p (i,j) else 0) +
      (if g j < g i then p (j,i) else 0) = p (i,j)
    rcases lt_trichotomy (g i) (g j) with h|h|h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), add_zero]
    · obtain rfl := g.injective h
      simp [p]
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), zero_add, pswap]
  have z := step s
  rw [edges, peq, Fintype.sum_prod_type] at z
  exact z

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/Cost -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology Classical

variable {ι κ : Type} {G : QGroup} {a : ℕ}

namespace Edges

lemma rev_flip (E : Edges ι (Profile G)) (i j : ι) : (E i j).rev = E j i := E.flip i j

lemma cost_eq [Fintype ι] (B : Edges ι (Profile G)) (i : ι) :
    B.cost i = ∑ j, (B j i).mass := finsum_eq_sum_of_fintype _

lemma cost_eq_comass [Fintype ι] (B : Edges ι (Profile G)) (i : ι) :
    B.cost i = ∑ j, (B i j).comass := by
  simp only [cost_eq, ← Profile.mass_rev, rev_flip]

@[simp] lemma cost_zero : (0 : Edges ι (Profile G)).cost = 0 := by
  funext; simp [cost]

lemma cost_nonneg [Finite ι] (B : Edges ι (Profile G)) (i : ι) : 0 ≤ B.cost i := by
  let := Fintype.ofFinite ι
  exact cost_eq B i ▸ Finset.sum_nonneg (fun _ _ => Profile.mass_nonneg _)

@[simp] lemma cost_add [Finite ι] (B B' : Edges ι (Profile G)) :
    (B+B').cost = B.cost + B'.cost := by
  let := Fintype.ofFinite ι
  funext
  simp [cost_eq, Finset.sum_add_distrib]

lemma cost_reindex [Finite ι] [Finite κ] (B : Edges ι (Profile G)) (f : κ ≃ ι) :
    (B.submatrix f).cost = B.cost ∘ f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  funext i
  simp only [Function.comp_apply, cost_eq]
  exact f.sum_comp fun j => (B j (f i)).mass

lemma cost_erase [Finite ι] (B : Edges ι (Profile G)) (x : ι) (i : {j // j ≠ x}) :
    (B.erase x).cost i = B.cost i - (B x i).mass := by
  classical
  let := Fintype.ofFinite ι
  rw [eq_sub_iff_add_eq, cost_eq, cost_eq]
  exact sum_verase x (fun j => (B j i).mass)

lemma cost_block_inl [Finite ι] [Fintype κ] (B : Edges ι (Profile G)) (C : Edges κ (Profile G))
    (g : ι → κ → Profile G) (i : ι) :
    (B.block C g).cost (.inl i) = B.cost i + ∑ j, (g i j).comass := by
  let := Fintype.ofFinite ι
  simp [cost_eq, Fintype.sum_sum_type]

lemma cost_block_inr [Fintype ι] [Finite κ] (B : Edges ι (Profile G)) (C : Edges κ (Profile G))
    (g : ι → κ → Profile G) (j : κ) :
    (B.block C g).cost (.inr j) = C.cost j + ∑ i, (g i j).mass := by
  let := Fintype.ofFinite κ
  simp [cost_eq, Fintype.sum_sum_type, add_comm]

@[simp] lemma cost_aug_inl [Finite ι] (B : Edges ι (Profile G)) (p : ι → Profile G) (i : ι) :
    (B.aug p).cost (.inl i) = B.cost i + (p i).comass := by
  simp [aug, cost_block_inl]

lemma cost_aug_inr [Fintype ι] (B : Edges ι (Profile G)) (p : ι → Profile G) (u : Unit) :
    (B.aug p).cost (.inr u) = ∑ i, (p i).mass := by
  simp [aug, cost_block_inr]

lemma cost_single [Finite ι] {i j : ι} (h : i ≠ j) (p : Profile G) :
    (single i j p).cost = atOne i p.comass + atOne j p.mass := by
  classical
  let := Fintype.ofFinite ι
  funext a
  by_cases h₁ : a = i
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h, add_zero, cost_eq,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h']
  by_cases h₂ : a = j
  · subst a
    rw [Pi.add_apply, atOne_self, atOne_other h₁, zero_add, cost_eq,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [h]
    · intro x _ h'
      simp [single_apply, h, h', h₁]
  simp [cost_eq, single_apply, h, h₁, h₂]

lemma cost_mono [Finite ι] {E F : Edges ι (Profile G)} (h : ∀ i j, E i j ≤ F i j) :
    E.cost ≤ F.cost := by
  let := Fintype.ofFinite ι
  intro i
  rw [cost_eq, cost_eq]
  exact Finset.sum_le_sum fun j _ => Profile.mass_mono (h j i)

lemma cost_block_zero [Finite ι] [Finite κ] (E : Edges ι (Profile G)) (F : Edges κ (Profile G)) :
    (E.block F 0).cost = Sum.elim E.cost F.cost := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  funext i
  cases i <;> simp [cost_block_inl, cost_block_inr]

lemma cost_aug [Fintype ι] (E : Edges ι (Profile G)) (p : ι → Profile G) :
    (E.aug p).cost = vaug (E.cost + fun i => (p i).comass) (∑ i, (p i).mass) := by
  funext i
  cases i <;> simp [cost_aug_inr]

lemma tendsto_cost [Finite ι] {α : Type*} {l : Filter α}
    {E : α → Edges ι (Profile G)} {F : Edges ι (Profile G)}
    (h : ∀ i j, Tendsto (fun n => E n i j) l (𝓝 (F i j))) :
    Tendsto (fun n => (E n).cost) l (𝓝 F.cost) := by
  let := Fintype.ofFinite ι
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp_rw [cost_eq]
  exact tendsto_finsetSum _ fun j _ => Profile.continuous_mass.continuousAt.tendsto.comp (h j i)

@[simp] lemma lsc_zero : (0 : Edges ι (Profile G)).Lsc := fun _ _ => Profile.lsc_zero

lemma Lsc.add {E F : Edges ι (Profile G)} (h : E.Lsc) (g : F.Lsc) : (E+F).Lsc :=
  fun i j => (h i j).add (g i j)

lemma Lsc.block {E : Edges ι (Profile G)} {F : Edges κ (Profile G)}
    (h : E.Lsc) (g : F.Lsc) {p : ι → κ → Profile G} (hp : ∀ i j, (p i j).Lsc) :
    (E.block F p).Lsc := by
  rintro (i|i) (j|j)
  · exact h _ _
  · exact hp _ _
  · exact (hp j i).rev
  · exact g _ _

lemma Lsc.aug {E : Edges ι (Profile G)} (h : E.Lsc)
    {p : ι → Profile G} (hp : ∀ i, (p i).Lsc) : (E.aug p).Lsc :=
  h.block lsc_zero (fun i _ => hp i)

lemma lsc_single (i j : ι) {P : Profile G} (h : P.Lsc) : (single i j P).Lsc := by
  intro x y
  rw [single_apply]
  split_ifs <;> first | exact Profile.lsc_zero | exact h | exact h.rev

end Edges

namespace Sky

variable (S : Sky G a)

@[simp] lemma raw_add_cost [Finite ι] (E : Edges ι (Profile G)) (k : ι → ℝ) :
    S.raw E (k + E.cost) = S.vol E k := by rw [raw, add_sub_cancel_right]

lemma raw_aug [Fintype ι] (E : Edges ι (Profile G)) (p : ι → Profile G) (w : ι → ℝ) (W : ℝ) :
    S.raw (E.aug p) (vaug w W) =
      S.vol (E.aug p) (vaug (w - E.cost - fun i => (p i).comass) (W - ∑ i, (p i).mass)) := by
  rw [raw, Edges.cost_aug, ← vaug_sub, sub_add_eq_sub_sub]

lemma raw_erase [Finite ι] (E : Edges ι (Profile G)) (w : ι → ℝ) (i : ι) :
    S.raw (E.erase i) (verase w i - fun j : {j // j ≠ i} => (E i j).mass) =
      S.vol (E.erase i) (verase (w - E.cost) i) := by
  unfold raw
  congr 1
  funext j
  simp only [Pi.sub_apply, verase_apply, Edges.cost_erase]
  abel

variable [S.Basic] [Finite ι] [Finite κ] {E : Edges ι (Profile G)}

lemma raw_vanish (h : E.Lsc) {w : ι → ℝ} {i : ι} (hw : w i ≤ E.cost i) :
    S.raw E w = 0 := S.vol_vanish h (i := i) (sub_nonpos.mpr hw)

lemma raw_reindex (h : E.Lsc) (f : κ ≃ ι) (w : ι → ℝ) :
    S.raw (E.submatrix f) (w ∘ f) = S.raw E w := by
  unfold raw
  rw [Edges.cost_reindex]
  exact Basic.reindex h f (w - E.cost)

lemma raw_mono (h : E.Lsc) : Monotone (S.raw E) := by
  intro _ _ hw
  exact (S.widthFn_vol h).mono (sub_le_sub_right hw _)

lemma widthFn_raw (h : E.Lsc) : WidthFn (S.raw E) where
  vanish hw := S.raw_vanish h (hw.trans (E.cost_nonneg _))
  secant w i s hs := by
    unfold raw
    rw [add_sub_right_comm]
    have z := (S.widthFn_vol h).secant (w-E.cost) i hs
    refine ⟨z.1, z.2.trans (mul_le_mul_of_nonneg_left (budget_mono ?_) hs)⟩
    exact fun j => sub_le_self _ (E.cost_nonneg j)

open MeasureTheory

lemma integrable_raw (h : E.Lsc) (w : ι → ℝ) (i : ι)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ) :
    Integrable (fun x => S.raw E (w + atOne i x)) μ := by
  have hc : Continuous (fun x => S.raw E (w + atOne i x)) :=
    (S.continuous_raw h).comp (continuous_const.add (continuous_atOne _))
  refine ((integrable_const (S.raw E w)).add
    (hμ.abs.mul_const (budget (verase w i)))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (S.raw_nonneg _ _)]
  have z := (S.widthFn_raw h).secant_abs w i x 0
  rw [atOne_zero, add_zero, sub_zero] at z
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans z)

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Volume/CostProfile -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


variable {ι κ : Type} {G : QGroup} {a : ℕ}

lemma Edges.cost_profile (B : Edges ι Packet) (h : G.Full) : (B.profile G).cost = B.fee := by
  funext
  simp [cost, fee, Packet.mass_profile _ h]

lemma Edges.fee_aug [Fintype ι] (B : Edges ι Packet) (p : ι → Packet) :
    (B.aug p).fee = vaug (B.fee + fun i => (p i).comass) (∑ i, (p i).mass) := by
  funext i
  cases i <;> simp [Edges.fee_aug_inr]

namespace Sky

variable (S : Sky G a) [S.Basic] (B : Edges ι Packet)

lemma raw_profile [Finite ι] (w : ι → ℝ) :
    S.raw (B.profile G) w = S.v B (w - B.fee) := by
  rw [raw, v, B.cost_profile S.full]

lemma v_eq_raw [Finite ι] (k : ι → ℝ) :
    S.v B k = S.raw (B.profile G) (k + B.fee) := by
  rw [raw_profile, add_sub_cancel_right]

lemma v_aug_eq_raw [Fintype ι] (p : ι → Packet) (k : ι → ℝ) (t : ℝ) :
    S.v (B.aug p) (vaug k t) =
      S.raw ((B.profile G).aug (fun i => (p i).profile G))
        (vaug (k + B.fee + fun i => (p i).comass) (t + ∑ i, (p i).mass)) := by
  rw [v_eq_raw, Edges.profile_aug, Edges.fee_aug, ← vaug_add, add_assoc]

lemma v_add_pay_le [Finite ι] (A : Edges ι Packet) (k : ι → ℝ) :
    S.v (B + A) (k - A.fee) ≤ S.v B k := by
  rw [v_eq_raw, Edges.fee_add, add_comm B.fee, ← add_assoc, sub_add_cancel, v_eq_raw]
  apply Basic.raw_le (B.profile_lsc _) ((B+A).profile_lsc _)
  rw [Edges.profile_add]
  intro i j
  rw [Edges.add_apply]
  exact le_self_add

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

/- C09/Energy/Shrink -/
section
open Set Filter
open scoped Quaternion Topology

namespace Conjectures.Bsd.LowerWaveFV1

namespace Wave

/-- Density scaling factor, increasing to one. -/
def trimFactor (n : ℕ) : ℝ := 1 - 1 / ((n:ℝ) + 2)

lemma trimFactor_pos (n : ℕ) : 0 < trimFactor n := by
  rw [trimFactor, sub_pos, div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

lemma trimFactor_lt_one (n : ℕ) : trimFactor n < 1 :=
  sub_lt_self _ (by positivity)

lemma strictMono_trimFactor : StrictMono trimFactor := by
  intro n m h
  unfold trimFactor
  gcongr

lemma tendsto_trimFactor : Tendsto trimFactor atTop (𝓝 1) := by
  have : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [sub_zero] using! (tendsto_const_nhds (x := (1:ℝ))).sub
    (tendsto_const_nhds.div_atTop this (a := (1:ℝ)))

variable (w : Wave)

def margin (n : ℕ) : ℝ := (1 - trimFactor n) * (w.L - 1) / 2


lemma margin_pos (n : ℕ) : 0 < w.margin n :=
  div_pos (mul_pos (sub_pos.mpr (trimFactor_lt_one n))
    (sub_pos.mpr w.one_lt_L)) (by norm_num)

lemma margin_lt (n : ℕ) : 1 + 2 * w.margin n < w.L := by
  have := mul_pos (trimFactor_pos n) (sub_pos.mpr w.one_lt_L)
  unfold margin
  linarith

lemma strictAnti_margin : StrictAnti w.margin := by
  intro n m h
  have := sub_pos.mpr w.one_lt_L
  unfold margin
  gcongr
  exact strictMono_trimFactor h

lemma tendsto_margin : Tendsto w.margin atTop (𝓝 0) := by
  simpa using! (((tendsto_trimFactor.const_sub 1).mul_const (w.L-1)).div_const 2)

/-- Scaling of moments. -/
def gain (n : ℕ) : ℝ := trimFactor n * (w.L - 2 * w.margin n) / w.L

lemma gain_pos (n : ℕ) : 0 < w.gain n :=
  div_pos (mul_pos (trimFactor_pos n) (by linarith [w.margin_lt n])) w.L_pos

lemma gain_lt_one (n : ℕ) : w.gain n < 1 := by
  rw [gain, div_lt_one w.L_pos]
  exact lt_trans (mul_lt_of_lt_one_left (by linarith [w.margin_lt n])
    (trimFactor_lt_one n)) (by linarith [w.margin_pos n])

lemma tendsto_gain : Tendsto w.gain atTop (𝓝 1) := by
  simpa [w.L_pos.ne'] using!
    (tendsto_trimFactor.mul ((w.tendsto_margin.const_mul 2).const_sub w.L)).div_const w.L

/-- Trim the interval and decrease density. -/
def shrink (n : ℕ) : Wave where
  q := w.gain n • w.q
  b := w.gain n * w.b
  left := w.left + w.margin n
  right := w.right - w.margin n
  amp := by
    rw [norm_smul, Real.norm_of_nonneg (w.gain_pos n).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left w.amp (w.gain_pos n).le
  len := by
    have := w.margin_lt n
    unfold L at this
    linarith

section
variable (n : ℕ)

lemma q_shrink : (w.shrink n).q = w.gain n • w.q := rfl
lemma b_shrink : (w.shrink n).b = w.gain n * w.b := rfl
lemma left_shrink : (w.shrink n).left = w.left + w.margin n := rfl
lemma right_shrink : (w.shrink n).right = w.right - w.margin n := rfl

lemma L_shrink : (w.shrink n).L = w.L - 2 * w.margin n := by
  rw [L, left_shrink, right_shrink, L]
  ring

lemma star_shrink : star (w.shrink n) = (star w).shrink n := by
  apply Wave.ext <;> simp [q_shrink, b_shrink, left_shrink, right_shrink,
    gain, margin] <;> ring

lemma b_shrink_le : (w.shrink n).b ≤ w.b :=
  mul_le_of_le_one_left w.b_nonneg (w.gain_lt_one n).le

lemma gain_div : w.gain n / (w.shrink n).L = trimFactor n / w.L := by
  rw [gain, ← L_shrink]
  have := (w.shrink n).L_pos.ne'
  field_simp

lemma b_div_shrink_le : (w.shrink n).b / (w.shrink n).L ≤ w.b / w.L := by
  rw [b_shrink, mul_comm, mul_div_assoc, gain_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right w.b_nonneg (trimFactor_lt_one n).le) w.L_pos.le

lemma δ_shrink_le : (w.shrink n).δ ≤ w.δ := by
  have h (v : Wave) : v.δ = (v.b / v.L) * Real.sqrt v.L := by
    rw [δ, div_mul_eq_mul_div, div_eq_div_iff (Real.sqrt_pos.mpr v.L_pos).ne'
      v.L_pos.ne', mul_assoc, Real.mul_self_sqrt v.L_pos.le]
  rw [h, h]
  exact mul_le_mul (w.b_div_shrink_le n)
    (Real.sqrt_le_sqrt (by rw [L_shrink]; linarith [w.margin_pos n]))
    (Real.sqrt_nonneg _) (div_nonneg w.b_nonneg w.L_pos.le)

lemma mass_shrink_le : (w.shrink n).mass ≤ w.mass := by
  simp only [mass, mul_div_assoc]
  refine mul_le_mul ?_ (w.b_div_shrink_le n)
    (div_nonneg (b_nonneg _) (L_pos _).le) ?_
  · rw [left_shrink, right_shrink]
    gcongr <;> linarith [w.margin_pos n]
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (by linarith [w.left_lt_right])))

lemma comass_shrink_le : (w.shrink n).comass ≤ w.comass := by
  rw [comass, star_shrink]
  exact mass_shrink_le _ _

end

lemma tendsto_q_shrink :
    Tendsto (fun n => (w.shrink n).q) atTop (𝓝 w.q) := by
  simpa [q_shrink] using w.tendsto_gain.smul (tendsto_const_nhds (x := w.q))

lemma tendsto_b_shrink :
    Tendsto (fun n => (w.shrink n).b) atTop (𝓝 w.b) := by
  simpa [b_shrink] using w.tendsto_gain.mul_const w.b

lemma tendsto_left_shrink :
    Tendsto (fun n => (w.shrink n).left) atTop (𝓝 w.left) := by
  simpa [left_shrink] using w.tendsto_margin.const_add w.left

lemma tendsto_right_shrink :
    Tendsto (fun n => (w.shrink n).right) atTop (𝓝 w.right) := by
  simpa [right_shrink] using w.tendsto_margin.const_sub w.right

lemma tendsto_L_shrink :
    Tendsto (fun n => (w.shrink n).L) atTop (𝓝 w.L) :=
  w.tendsto_right_shrink.sub w.tendsto_left_shrink

lemma tendsto_δ_shrink :
    Tendsto (fun n => (w.shrink n).δ) atTop (𝓝 w.δ) :=
  w.tendsto_b_shrink.div w.tendsto_L_shrink.sqrt (Real.sqrt_pos.mpr w.L_pos).ne'

lemma tendsto_mass_shrink :
    Tendsto (fun n => (w.shrink n).mass) atTop (𝓝 w.mass) :=
  ((((w.tendsto_left_shrink.neg.div_const 2).rexp.sub
    (w.tendsto_right_shrink.neg.div_const 2).rexp).const_mul 2).mul
      w.tendsto_b_shrink).div w.tendsto_L_shrink w.L_pos.ne'

lemma tendsto_comass_shrink :
    Tendsto (fun n => (w.shrink n).comass) atTop (𝓝 w.comass) := by
  simp only [comass, star_shrink]
  exact tendsto_mass_shrink _

variable {G : QGroup}

lemma harmonic_shrink (n : ℕ) (x : G) :
    (w.shrink n).harmonic x = w.gain n * w.harmonic x := by
  rw [harmonic, harmonic, q_shrink, b_shrink, real_inner_smul_right]
  ring

lemma density_shrink (n : ℕ) (z : Z G) :
    (w.shrink n).density z = trimFactor n * w.density z := by
  rw [density, density, harmonic_shrink, mul_comm (w.gain n), ← mul_assoc,
    mul_div_assoc, gain_div]
  ring

lemma I_shrink_subset (n : ℕ) : (w.shrink n).I ⊆ w.I := by
  rw [I, left_shrink, right_shrink]
  exact Ioo_subset_Ioo (by linarith [w.margin_pos n]) (by linarith [w.margin_pos n])

lemma tendsto_profile_shrink (z : Z G) :
    Tendsto (fun n => (w.shrink n).profile G z) atTop (𝓝 (w.profile G z)) := by
  by_cases hz : z.t ∈ w.I
  · rw [profile_of_mem w hz, ← one_mul (w.density z)]
    refine (tendsto_trimFactor.mul_const _).congr' ?_
    filter_upwards [w.tendsto_left_shrink.eventually (gt_mem_nhds hz.1),
      w.tendsto_right_shrink.eventually (lt_mem_nhds hz.2)] with n hn hn'
    rw [profile_of_mem _ (show z.t ∈ (w.shrink n).I from ⟨hn,hn'⟩),
      density_shrink]
  · rw [profile_of_notMem w hz]
    refine tendsto_const_nhds.congr fun n => ?_
    exact (profile_of_notMem _ (fun h => hz (w.I_shrink_subset n h))).symm

private lemma density_pos_iff (z : Z G) : 0 < w.density z ↔ 0 < w.b := by
  rw [density, div_pos_iff_of_pos_right w.L_pos,
    mul_pos_iff_of_pos_left (Real.exp_pos _)]
  constructor <;> intro h <;> linarith [w.harmonic_bounds z.g]

private lemma closure_hypo {y : Z G × ℝ} (hy : y ∈ closure (w.profile G).hypo) :
    y.1.t ∈ Icc w.left w.right ∧ 0 ≤ y.2 ∧ y.2 ≤ w.density y.1 ∧ 0 < w.b := by
  have hclosed : IsClosed {y : Z G × ℝ | y.1.t ∈ Icc w.left w.right ∧
      0 ≤ y.2 ∧ y.2 ≤ w.density y.1 ∧ 0 < w.b} :=
    (isClosed_Icc.preimage (Z.continuous_t.comp continuous_fst)).inter
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd (w.continuous_density.comp continuous_fst)).inter
          (show IsClosed { _y : Z G × ℝ | 0 < w.b } by by_cases h : 0 < w.b <;> simp [h])))
  refine closure_minimal ?_ hclosed hy
  rintro y ⟨h0,h⟩
  have hm : y.1.t ∈ w.I := by
    by_contra hn
    rw [w.profile_of_notMem hn] at h
    exact h.not_ge h0
  rw [w.profile_of_mem hm] at h
  exact ⟨Ioo_subset_Icc_self hm,h0,h.le,(w.density_pos_iff _).mp (h0.trans_lt h)⟩

lemma compactlyBelow_shrink_shrink (G : QGroup) {m n : ℕ} (hmn : m < n) :
    Profile.CompactlyBelow ((w.shrink m).profile G) ((w.shrink n).profile G) := by
  intro y hy
  obtain ⟨ht,h0,h,hb⟩ := closure_hypo _ hy
  refine ⟨h0, h.trans_lt ?_⟩
  have ht' : y.1.t ∈ (w.shrink n).I := by
    rw [left_shrink, right_shrink] at ht
    rw [I, left_shrink, right_shrink]
    constructor <;> linarith [ht.1, ht.2, w.strictAnti_margin hmn]
  rw [profile_of_mem _ ht', density_shrink, density_shrink]
  exact mul_lt_mul_of_pos_right (strictMono_trimFactor hmn)
    ((w.density_pos_iff _).mpr (hb.trans_le (w.b_shrink_le m)))

end Wave

namespace Packet

/-- Exhaustion by smaller packets. -/
def shrink (p : Packet) (n : ℕ) : Packet :=
  fold (fun w => (w.shrink n).packet) p

@[simp] lemma shrink_zero (n : ℕ) : (0 : Packet).shrink n = 0 := fold_zero _

@[simp] lemma shrink_packet (w : Wave) (n : ℕ) :
    w.packet.shrink n = (w.shrink n).packet := fold_packet _ _

@[simp] lemma shrink_add (p t : Packet) (n : ℕ) :
    (p + t).shrink n = p.shrink n + t.shrink n := fold_add _ _ _

variable (p : Packet)

lemma star_shrink (n : ℕ) : star (p.shrink n) = (star p).shrink n := by
  induction p using Packet.induction <;> simp [Wave.star_shrink, *]

lemma b_shrink_le (n : ℕ) : (p.shrink n).b ≤ p.b := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.b_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, b_add, b_add]
    exact add_le_add ih jh

lemma δ_shrink_le (n : ℕ) : (p.shrink n).δ ≤ p.δ := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.δ_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, δ_add, δ_add]
    exact add_le_add ih jh

lemma mass_shrink_le (n : ℕ) : (p.shrink n).mass ≤ p.mass := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.mass_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, mass_add, mass_add]
    exact add_le_add ih jh

lemma comass_shrink_le (n : ℕ) : (p.shrink n).comass ≤ p.comass := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.comass_shrink_le]
  | add _ _ ih jh =>
    rw [shrink_add, comass_add, comass_add]
    exact add_le_add ih jh

lemma tendsto_q_shrink :
    Tendsto (fun n => (p.shrink n).q) atTop (𝓝 p.q) := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.tendsto_q_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_b_shrink :
    Tendsto (fun n => (p.shrink n).b) atTop (𝓝 p.b) := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.tendsto_b_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_δ_shrink :
    Tendsto (fun n => (p.shrink n).δ) atTop (𝓝 p.δ) := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.tendsto_δ_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_mass_shrink :
    Tendsto (fun n => (p.shrink n).mass) atTop (𝓝 p.mass) := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.tendsto_mass_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_comass_shrink :
    Tendsto (fun n => (p.shrink n).comass) atTop (𝓝 p.comass) := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.tendsto_comass_shrink]
  | add _ _ ih jh => simpa using ih.add jh

lemma tendsto_profile_shrink {G : QGroup} (z : Z G) :
    Tendsto (fun n => (p.shrink n).profile G z) atTop (𝓝 (p.profile G z)) := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simp [w.tendsto_profile_shrink]
  | add _ _ ih jh => simpa using ih.add jh

end Packet
end Conjectures.Bsd.LowerWaveFV1

end

/- C09/Energy/Exhaust -/
section
open Set Filter

namespace Conjectures.Bsd.SeedC08.Profile

variable {G : QGroup} {P Q R S : Profile G}

namespace CompactlyBelow

/-- Pointwise slack characterization; no lower semicontinuity needed. -/
lemma iff_local :
    Profile.CompactlyBelow P Q ↔ ∀ y, ∃ δ > 0, ∀ ⦃x⦄, 0 < P x → dist x y < δ → P x + δ ≤ Q y := by
  constructor
  · intro h y
    have hy : (y,Q y) ∉ closure P.hypo := fun hy => (lt_irrefl _ (h hy).2)
    obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ hy
    refine ⟨d/2, half_pos hd, ?_⟩
    intro x hx hxy
    by_contra! bad
    have hm : (x, max 0 (Q y - d/2)) ∈ P.hypo :=
      ⟨le_max_left .., max_lt hx (by linarith)⟩
    refine hd' ?_ (subset_closure hm)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    dsimp
    constructor
    · linarith
    · constructor
      · linarith [le_max_right (0:ℝ) (Q y - d/2)]
      · exact lt_of_le_of_lt (sub_nonpos.mpr (max_le (Q.nonneg y) (by linarith))) hd
  · intro h p hp
    obtain ⟨d,hd,hd'⟩ := h p.1
    obtain ⟨q,hq,hqp⟩ := Metric.mem_closure_iff.mp hp d hd
    rw [dist_comm, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hqp
    have := hd' (hq.1.trans_lt hq.2) hqp.1
    exact ⟨nonneg_of_mem_closure_hypo hp, by linarith [hqp.2.1, hq.2]⟩

lemma add (h : Profile.CompactlyBelow P Q) (g : Profile.CompactlyBelow R S) : Profile.CompactlyBelow (P + R) (Q + S) := by
  rw [iff_local] at *
  intro y
  obtain ⟨a,ha,hP⟩ := h y
  obtain ⟨b,hb,hR⟩ := g y
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro x hx hxy
  rw [add_apply] at hx
  rw [add_apply, add_apply]
  rw [lt_min_iff] at hxy
  rcases (P.nonneg x).eq_or_lt with hp | hp
  · have := hR (x := x) (by linarith) hxy.2
    linarith [min_le_right a b, Q.nonneg y]
  · have hr : R x ≤ S y := by
      rcases (R.nonneg x).eq_or_lt with hr | hr
      · exact le_trans hr.ge (S.nonneg y)
      · linarith [hR hr hxy.2]
    linarith [hP hp hxy.1, min_le_left a b]

end CompactlyBelow
end Conjectures.Bsd.SeedC08.Profile

namespace Conjectures.Bsd.LowerWaveFV1.Packet


variable (p : Packet) (G : QGroup)

lemma compactlyBelow_shrink_shrink {m n : ℕ} (hmn : m < n) :
    Profile.CompactlyBelow ((p.shrink m).profile G) ((p.shrink n).profile G) := by
  induction p using Packet.induction with
  | zero => simp
  | wave w => simpa using w.compactlyBelow_shrink_shrink G hmn
  | add _ _ ih jh => simpa using ih.add jh

lemma monotone_profile_shrink : Monotone (fun n => (p.shrink n).profile G) :=
  monotone_nat_of_le_succ fun n => (p.compactlyBelow_shrink_shrink G (lt_add_one n)).le

lemma profile_shrink_le (n : ℕ) : (p.shrink n).profile G ≤ p.profile G := by
  intro z
  exact ge_of_tendsto (p.tendsto_profile_shrink z)
    ((eventually_ge_atTop n).mono fun _ hm => p.monotone_profile_shrink G hm z)

lemma shrink_compactlyBelow (n : ℕ) :
    Profile.CompactlyBelow ((p.shrink n).profile G) (p.profile G) :=
  (p.compactlyBelow_shrink_shrink G (lt_add_one n)).trans_le (p.profile_shrink_le G _)

lemma shrink_exhausts :
    Profile.Exhausts (fun n => (p.shrink n).profile G) (p.profile G) :=
  ⟨fun _ => lsc_profile G _, p.shrink_compactlyBelow G, p.monotone_profile_shrink G,
    p.tendsto_profile_shrink⟩

end Conjectures.Bsd.LowerWaveFV1.Packet

end

/- C09/Volume/Shrink -/
namespace Conjectures.Bsd.SpineP677.C09.Raw


open Filter
open scoped Topology

variable {ι : Type} {G : QGroup} {a : ℕ}

namespace Edges

def shrink (B : Edges ι Packet) (n : ℕ) : Edges ι Packet :=
  B.map (fun p => p.shrink n) (Packet.shrink_zero n)
    (fun p => (p.star_shrink n).symm)

@[simp] lemma shrink_apply (B : Edges ι Packet) (n : ℕ) (i j : ι) :
    B.shrink n i j = (B i j).shrink n := rfl

@[simp] lemma shrink_zero (n : ℕ) : (0 : Edges ι Packet).shrink n = 0 := map_zero ..

@[simp] lemma shrink_add (A B : Edges ι Packet) (n : ℕ) :
    (A + B).shrink n = A.shrink n + B.shrink n := by apply ext; intro i j; simp

@[simp] lemma shrink_single (x y : ι) (p : Packet) (n : ℕ) :
    (single x y p).shrink n = single x y (p.shrink n) := by
  apply ext; intro i j
  simp only [shrink_apply, single_apply, Packet.star_shrink]
  split_ifs <;> simp

lemma tendsto_fee_shrink [Finite ι] (B : Edges ι Packet) :
    Tendsto (fun n => (B.shrink n).fee) atTop (𝓝 B.fee) := by
  let := Fintype.ofFinite ι
  refine tendsto_pi_nhds.mpr fun i => ?_
  simp_rw [fee_eq]
  exact tendsto_finsetSum _ fun j _ => (B j i).tendsto_mass_shrink

end Edges

namespace Sky

class ShrinkLaw (S : Sky G a) : Prop where
  raw_shrink {ι : Type} [Finite ι] (B : Edges ι Packet) (w : ι → ℝ) :
    Tendsto (fun n => S.raw ((B.shrink n).profile G) w) atTop (𝓝 (S.raw (B.profile G) w))

variable (S : Sky G a) [S.Basic] [S.ShrinkLaw]

lemma v_shrink [Finite ι] (B : Edges ι Packet) {k : ℕ → ι → ℝ} {l : ι → ℝ}
    (hk : Tendsto k atTop (𝓝 l)) :
    Tendsto (fun n => S.v (B.shrink n) (k n)) atTop (𝓝 (S.v B l)) := by
  have t := tendsto_const_nhds (x := l + B.fee) |>.sub B.tendsto_fee_shrink
  rw [add_sub_cancel_right] at t
  have h := ShrinkLaw.raw_shrink (S := S) B (l + B.fee)
  simp only [raw_profile, add_sub_cancel_right] at h
  simpa only [sub_add_cancel, zero_add] using (S.v_sub_tendsto B.shrink hk t).add h

end Sky
end Conjectures.Bsd.SpineP677.C09.Raw

end
