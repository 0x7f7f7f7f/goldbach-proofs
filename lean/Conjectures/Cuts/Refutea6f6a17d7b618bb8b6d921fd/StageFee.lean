import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows3

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C03.StageRef -/
noncomputable section FromC03StageRef

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage
open AR

variable {P : Type} {ν : P → ℝ}
variable (S : Stage ν) {A B : S.F}

abbrev Ref (A : S.F) := (v : P) → S.Y v A

structure Valid (z : S.Ref A) : Prop where
  finite : Set.Finite {v | z v ≠ 0}
  cap (v) : Capped (z v)

def vol (z : S.Ref A) : ℝ :=
  ∑ᶠ v, ν v * len (z v)

def prize (z : S.Ref A) (x : S.X A) : ℝ :=
  ∑ᶠ v, ν v * charge (S.R v) x (z v)

def val (z : S.Ref A) (x : S.X A) : ℝ :=
  S.prize z x - (S.h x).untopD 0

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage

end
end
end FromC03StageRef

/- HW.G.Fee -/
noncomputable section FromHWGFee

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Finset
open scoped BigOperators Topology

variable {P : Type} {ν : P → ℝ}

namespace Bare

variable (S : Bare ν) {A B : S.F}

section
variable (v : P)

lemma charge_act (g : (Frame.Gate _ A B)) (x : S.X A) (z : S.Y v A) :
    charge (S.R v) ((Web.act _ g x)) ((Web.act _ g z)) = charge (S.R v) x z :=
  tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    ((S.solar v).tendsto_pair ..)
    (.of_forall fun _ => by simp only [← act_dil, S.R_act, Web.pair_act])

lemma charge_mix (I : Slots) (g : I.GLQ)
    (x : S.X ((Frame.box _ (S.F.copy I) A))) (z : S.Y v ((Frame.box _ (S.F.copy I) A))) :
    charge (S.R v) (mix I g x) (mix I g z) = charge (S.R v) x z :=
  tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    ((S.solar v).tendsto_pair ..)
    (.of_forall fun _ => by simp only [← mix_dil, S.R_mix, pair_mix])

lemma charge_stack (I : Slots) (x : I → S.X A) (z : I → S.Y v A) :
    charge (S.R v) (stack I x) (stack I z) = 𝔼 i, charge (S.R v) (x i) (z i) :=
  tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    (tendsto_avg fun _ => (S.solar v).tendsto_pair ..)
    (.of_forall fun _ => by simp only [← stack_dil, S.R_stack, pair_stack, expect_div])

lemma charge_ten (x : S.X A) (y : S.X B) (z : S.Y v A) (w : S.Y v B) :
    charge (S.R v) ((Web.ten _ x y)) ((Web.ten _ z w)) =
      charge (S.R v) x z + charge (S.R v) y w + len x * len w + len y * len z := by
  apply tendsto_nhds_unique_of_eventuallyEq ((S.solar v).tendsto_pair ..)
    (((((S.solar v).tendsto_pair ..).add ((S.solar v).tendsto_pair ..)).add_const _).add_const _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← ten_dil, S.R_ten, pair_ten_left_dev (S.center_dev_R ..) (S.center_dev_R ..),
    S.len_R, S.len_R, len_dil ht.le, len_dil ht.le]
  field_simp

end

variable (s : Finset P)

lemma fee_act (g : (Frame.Gate _ A B)) (x m : S.X A) (z : ∀ v, S.Y v A) :
    S.fee s ((Web.act _ g x)) ((Web.act _ g m)) (fun v => (Web.act _ g (z v))) = S.fee s x m z := by
  simp [fee, charge_act]

lemma fee_mix (I : Slots) (g : I.GLQ) (x m : S.X ((Frame.box _ (S.F.copy I) A)))
    (z : ∀ v, S.Y v ((Frame.box _ (S.F.copy I) A))) :
    S.fee s (mix I g x) (mix I g m) (fun v => mix I g (z v)) = S.fee s x m z := by
  simp [fee, charge_mix]

lemma fee_stack (I : Slots) (x m : I → S.X A) (z : I → ∀ v, S.Y v A) :
    S.fee s (stack I x) (stack I m) (fun v => stack I (fun i => z i v)) =
      𝔼 i, S.fee s (x i) (m i) (z i) := by
  simp [fee, charge_stack, pair_stack, expect_sum_comm, ← mul_expect, expect_sub_distrib]

lemma fee_ten (x : S.X A) (y : S.X B)
    {m : S.X A} {n : S.X B} {z : ∀ v, S.Y v A} {w : ∀ v, S.Y v B}
    (hm : ∀ v, len (z v) = len m) (hn : ∀ v, len (w v) = len n) :
    S.fee s ((Web.ten _ x y)) ((Web.ten _ m n)) (fun v => (Web.ten _ (z v) (w v))) = S.fee s x m z + S.fee s y n w := by
  rw [fee, fee, fee, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [charge_ten, pair_ten_left_dev (center_dev ..) (center_dev ..), hm, hn]
  ring

lemma fee_shift (x : S.X A) (t : ℝ)
    {m : S.X A} {z : ∀ v, S.Y v A} (hm : ∀ v, len (z v) = len m) :
    S.fee s (shift x t) m z = S.fee s x m z := by
  simp [fee, pair_shift_left, fun v => (S.solar (A := A) v).charge_shift_left, hm]

lemma fee_zero (m : S.X A) (z : ∀ v, S.Y v A) : S.fee s 0 m z = 0 := by
  simp [fee, fun v => (S.solar (A := A) v).charge_zero_left]

lemma fee_ref_zero (x : S.X A) : S.fee s x 0 0 = 0 := by
  simp [fee, fun v => (S.solar (A := A) v).charge_zero_right]

lemma fee_ref_shift (x m : S.X A) (z : ∀ v, S.Y v A) (t : ℝ) :
    S.fee s x (shift m t) (fun v => shift (z v) t) = S.fee s x m z := by
  simp [fee, pair_shift_right, fun v => (S.solar (A := A) v).charge_shift_right]

lemma fee_dil {t : ℝ} (ht : 0 ≤ t) (x m : S.X A) (z : ∀ v, S.Y v A) :
    S.fee s (dil t x) m z = t * S.fee s x m z := by
  rw [fee, fee, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [pair_dil_left ht, (S.solar v).charge_dil ht]
  ring

lemma fee_nonneg (x m : S.X A) : 0 ≤ S.fee s x m (fun v => S.R v m) :=
  sum_nonneg fun v _ => mul_nonneg (S.pos v).le (sub_nonneg.mpr ((S.solar v).pair_le_charge ..))

lemma tendsto_fee {ι : Type*} {l : Filter ι} {x m : ι → S.X A}
    {z : ι → ∀ v, S.Y v A} {x' m' z'}
    (hx : Tendsto x l (𝓝 x')) (hm : Tendsto m l (𝓝 m'))
    (hz : ∀ v, Tendsto (fun i => z i v) l (𝓝 (z' v))) :
    Tendsto (fun i => S.fee s (x i) (m i) (z i)) l (𝓝 (S.fee s x' m' z')) :=
  tendsto_finsetSum s fun v _ =>
    (((S.solar v).tendsto_charge hx (hz v)).sub (hx.pair hm)).const_mul _

lemma fee_sub_le (x y m : S.X A) (z : ∀ v, S.Y v A) :
    S.fee s x m z - S.fee s y m z ≤
      (∑ v ∈ s, ν v * (size (z v) + size m)) * dist x y := by
  rw [fee, fee, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (S.pos v).le
  linarith [(abs_le.mp ((S.solar v).abs_charge_sub_left x y (z v))).2,
    (abs_le.mp (abs_pair_sub_left x y m)).1]

end Bare

variable {S : Bare ν}

namespace Tests

variable (T : Tests S) {A : S.F}

lemma zero (A : S.F) : T.test (S.X.o A) 0 := by
  simpa using! T.anchor A 0

variable {m : S.X A} {z : ∀ v, S.Y v A}

lemma length (hm : T.test m z) (v : P) : len (z v) = len m := by
  simpa [len_shift, Lat.rate_one, ← sub_eq_add_neg, sub_eq_zero]
    using (T.centered hm v).len_zero

lemma shift (hm : T.test m z) (t : ℝ) :
    T.test (shift m t) (fun v => shift (z v) t) := by
  simpa [AR.anchor, ten_shift, Lat.act_shift] using
    T.act (S.F.unitor A) (T.ten hm (T.anchor _ t))

lemma fee_mono (hm : T.test m z) (x : S.X A)
    {s t} (hs : T.must ⊆ s) (hst : s ⊆ t) :
    S.fee s x m z ≤ S.fee t x m z := by
  refine sum_le_sum_of_subset_of_nonneg hst fun v _ hv => ?_
  rw [T.aligned hm v (fun h => hv (hs h))]
  exact mul_nonneg (S.pos v).le (sub_nonneg.mpr ((S.solar v).pair_le_charge ..))

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Tests

end
end
end FromHWGFee

/- HW.AR.BTCost -/
noncomputable section FromHWARBTCost

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

section
variable {X : Type*} [Lattice X] {f g : X → WithTop ℝ}

lemma Submod.add (hf : Submod f) (hg : Submod g) : Submod (fun x => f x + g x) := by
  intro x y
  rw [add_add_add_comm, add_add_add_comm (f x)]
  exact add_le_add (hf ..) (hg ..)

lemma Submod.mul (hf : Submod f) {c : ℝ} (hc : 0 ≤ c) : Submod (fun x => ↑c * f x) := by
  intro x y
  rw [← WT.wt_mul_add, ← WT.wt_mul_add]
  exact WT.mul_le hc (hf x y)

lemma submod_coe {f : X → ℝ} :
    Submod (fun x => ↑(f x)) ↔ ∀ x y, f (x ⊓ y) + f (x ⊔ y) ≤ f x + f y := by
  simp only [Submod, ← WithTop.coe_add, WithTop.coe_le_coe]

end

section
variable {X : Type*} [WBTCone X]

lemma submod_neg_pair (p : X) : Submod (fun x => ↑(-pair x p : ℝ)) :=
  submod_coe.mpr (fun x y => by linarith [pair_supermod x y p])

lemma ConeCost.hn_le {f g : X → WithTop ℝ} (hf : ConeCost f) (hg : ConeCost g)
    (h : ∀ x y, f (x ⊓ y) + g (x ⊔ y) ≤ f x + g y) :
    hn f ≤ hn g := by
  have w := (add_le_add (hf.support _) (hg.support _)).trans (h (hn f) (hn g))
  rw [hf.value, hg.value, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at w
  apply inf_eq_left.mp
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  linarith [size_sq_sort (hn f) (hn g), dist_sq_eq (hn f ⊓ hn g) (hn f),
    dist_sq_eq (hn f ⊔ hn g) (hn g), sq_nonneg (dist (hn f ⊔ hn g) (hn g))]

end

variable {X : Type*} [BTCone X] {f g : X → WithTop ℝ}

lemma btCost_neg_pair (p : X) : BTCost (fun x => ↑(-pair x p : ℝ)) :=
  ⟨neg_pair_cost p, submod_neg_pair p, -len p, fun x t => by
    rw [pair_shift_left, mul_neg, neg_add, WithTop.coe_add]⟩

namespace BTCost
variable (hf : BTCost f)
include hf

lemma add (hg : BTCost g) : BTCost (fun x => f x + g x) := by
  refine ⟨hf.toConeCost.add hg.toConeCost, hf.submod.add hg.submod, ?_⟩
  obtain ⟨a, ha⟩ := hf.shift
  obtain ⟨b, hb⟩ := hg.shift
  exact ⟨a + b, fun x t => by rw [ha, hb, mul_add, WithTop.coe_add, add_add_add_comm]⟩

lemma mul {c : ℝ} (hc : 0 ≤ c) : BTCost (fun x => ↑c * f x) := by
  refine ⟨hf.toConeCost.mul hc, hf.submod.mul hc, ?_⟩
  obtain ⟨a, ha⟩ := hf.shift
  exact ⟨c * a, fun x t => by rw [ha, WT.wt_mul_add, mul_left_comm t, WithTop.coe_mul c]⟩

lemma shift_value (x : X) (t : ℝ) :
    f (AR.shift x t) = f x + ↑(-(t * len (hn f)) : ℝ) := by
  obtain ⟨a, ha⟩ := hf.shift
  have h (t) : f (anchor t) = ↑(t * a : ℝ) := by rw [anchor, ha, hf.zero, zero_add]
  rw [ha, hf.toConeCost.len_hn h, mul_neg, neg_neg]

lemma anchor_value (t : ℝ) : f (anchor t) = ↑(-(t * len (hn f)) : ℝ) := by
  rw [anchor, hf.shift_value, hf.zero, zero_add]

lemma split (x : X) (t : ℝ) :
    f (x ⊓ anchor t) + f (x ⊔ anchor t) = f x + f (anchor t) := by
  apply (hf.submod ..).antisymm
  have h := hf.cadd (x ⊓ anchor t) (x ⊔ anchor t)
  rw [cadd_sort, cadd_anchor, hf.shift_value, ← hf.anchor_value] at h
  exact h

end BTCost

lemma pair_split (x : X) (t : ℝ) (p : X) :
    pair (x ⊓ anchor t) p + pair (x ⊔ anchor t) p = pair x p + pair (anchor t) p := by
  have h := (btCost_neg_pair p).split x t
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at h
  linarith

namespace BTCost

def Calibrated (f : X → WithTop ℝ) (x : X) : Prop :=
  f x = ↑(-pair x (hn f) : ℝ)

variable (hf : BTCost f)
include hf

lemma calibrated_hn : Calibrated f (hn f) := by
  rw [Calibrated, hf.value, pair_self]

lemma calibrated_anchor (t : ℝ) : Calibrated f (anchor t) := by
  rw [Calibrated, hf.anchor_value, pair_comm, pair_anchor]

lemma calibrated_shift {x} (hx : Calibrated f x) (t : ℝ) : Calibrated f (AR.shift x t) := by
  rw [Calibrated, hf.shift_value, hx, pair_shift_left, neg_add, WithTop.coe_add]

lemma calibrated_dil {x} (hx : Calibrated f x) (t : ℝ) : Calibrated f (dil t x) := by
  rcases le_total 0 t with ht | ht
  · rw [Calibrated, hf.homog ht, hx, pair_dil_left ht, ← mul_neg, WithTop.coe_mul]
  · rw [Calibrated, dil_nonpos ht, pair_zero_left, hf.zero, neg_zero, WithTop.coe_zero]

lemma calibrated_split {x} (hx : Calibrated f x) (t : ℝ) :
    Calibrated f (x ⊓ anchor t) ∧ Calibrated f (x ⊔ anchor t) := by
  have h := hf.split x t
  rw [hx, hf.calibrated_anchor t, ← WithTop.coe_add, ← neg_add, ← pair_split,
    neg_add, WithTop.coe_add] at h
  constructor
  · exact le_antisymm ((WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp
      ((add_le_add le_rfl (hf.support _)).trans_eq h)) (hf.support _)
  · exact le_antisymm ((WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp
      ((add_le_add (hf.support _) le_rfl).trans_eq h)) (hf.support _)

lemma calibrated_clip {x} (hx : Calibrated f x) (a b : ℝ) :
    Calibrated f (clip x a b) :=
  (hf.calibrated_split (hf.calibrated_split hx b).1 a).2

lemma isClosed_calibrated : IsClosed {x | Calibrated f x} := by
  have h (x : X) : Calibrated f x ↔ f x ≤ ↑(-pair x (hn f) : ℝ) :=
    ⟨le_of_eq, fun hx => hx.antisymm (hf.support _)⟩
  simp_rw [h]
  exact hf.lsc.isClosed_epigraph.preimage (continuous_id.prodMk
    (WithTop.continuous_coe.comp (continuous_id.pair continuous_const).neg))

end BTCost

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARBTCost

/- HW.AR.Arithmetic -/
noncomputable section FromHWARArithmetic

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

section
variable {X Y : Type*}

lemma rayPair_supermod [WBT X] (D : Tits X) (x y : X) :
    rayPair D x + rayPair D y ≤ rayPair D (x ⊓ y) + rayPair D (x ⊔ y) := by
  apply le_of_tendsto_of_tendsto
    ((tendsto_rayPair ..).add (tendsto_rayPair ..))
    ((tendsto_rayPair ..).add (tendsto_rayPair ..))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := dist_sq_sort (D t) (D t) x y
  rw [inf_idem, sup_idem] at h
  linarith

lemma IsSolar.charge_supermod [Cone X] [WBT Y] {R : X → Y} (hR : IsSolar R)
    (x : X) (z w : Y) :
    charge R x z + charge R x w ≤ charge R x (z ⊓ w) + charge R x (z ⊔ w) :=
  rayPair_supermod (hR.dir x) z w

lemma OrderedSolar.charge_mono_diff [BTCone X] [WBT Y] {R : X → Y} (hR : OrderedSolar R)
    {x y : X} {z w : Y} (hx : x ≤ y) (hz : z ≤ w) :
    charge R y z - charge R x z ≤ charge R y w - charge R x w := by
  apply le_of_tendsto_of_tendsto
    ((hR.tendsto_pair ..).sub (hR.tendsto_pair ..))
    ((hR.tendsto_pair ..).sub (hR.tendsto_pair ..))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (pair_mono_diff (hR.mono (dil_mono _ hx)) hz) ht.le

end

section
variable {ι : Type*} (ν : ι → ℝ)
    {X : Type*} [WBTCone X] {Y : ι → Type*} [∀ i, Cat (Y i)]
    (R : ∀ i, X → Y i) (h : X → WithTop ℝ)
    (s : Finset ι) (z : ∀ i, Y i)

lemma aug_submod_iff :
    Submod (aug ν R h s z 0) ↔
    ∀ x y, h (x ⊓ y) + h (x ⊔ y) +
      ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
        charge (R i) (x ⊓ y) (z i) - charge (R i) (x ⊔ y) (z i)) : ℝ) ≤
      h x + h y := by
  refine forall₂_congr fun x y => ?_
  simp only [aug_zero_ref, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [add_add_add_comm, add_add_add_comm (h x), ← WithTop.coe_add, ← WithTop.coe_add,
    WT.le_slide, add_assoc, ← WithTop.coe_add]
  ring_nf

lemma submod_aug_of_zero (f : X) (hz : Submod (aug ν R h s z 0)) :
    Submod (aug ν R h s z f) := by
  rw [aug_pair]
  exact hz.add (submod_neg_pair f)

end

namespace Arithmetic

variable {ι : Type*} {ν : ι → ℝ}
    {X : Type*} [BTCone X] {Y : ι → Type*} [∀ i, WBT (Y i)]
    {R : ∀ i, X → Y i} {h : X → WithTop ℝ}
    (H : Arithmetic ν R h)
    (s : Finset ι) (z w : ∀ i, Y i) (f g x y : X)
include H

lemma ordered (i) : OrderedSolar (R i) := ⟨H.solar i, H.mono i⟩

lemma restrict {μ : ι → ℝ} (hμ : 0 ≤ μ) (hle : μ ≤ ν) :
    Arithmetic μ R h :=
  ⟨H.toGoodHeight.restrict hμ hle, H.mono, fun _ z =>
    (aug_submod_iff ..).mpr fun x y => sum_restrict hμ hle
      (fun t _ => (aug_submod_iff ..).mp (H.aug_submod t z) x y)⟩

lemma aug_bt : BTCost (aug ν R h s z f) :=
  ⟨H.aug_cost .., submod_aug_of_zero _ _ _ _ _ _ (H.aug_submod s z),
    _, H.aug_shift s z f⟩

lemma btCost : BTCost h := by
  rw [← aug_empty ν R h 0]
  exact H.aug_bt ..

lemma submod : Submod h := H.btCost.submod

lemma sort_bound : h (x ⊓ y) + h (x ⊔ y) +
      ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
        charge (R i) (x ⊓ y) (z i) - charge (R i) (x ⊔ y) (z i)) : ℝ) ≤
      h x + h y :=
  (aug_submod_iff ..).mp (H.aug_submod s z) x y

variable {z w f g x y}

lemma reward_mono_diff (hz : ∀ i ∈ s, z i ≤ w i) (hf : f ≤ g) (hx : x ≤ y) :
    reward ν R s z f y - reward ν R s z f x ≤ reward ν R s w g y - reward ν R s w g x := by
  unfold reward
  simp only [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]
  exact add_le_add (pair_mono_diff hx hf) (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left ((H.ordered i).charge_mono_diff hx (hz i hi)) (H.weights i))

lemma hn_mono (hz : ∀ i ∈ s, z i ≤ w i) (hf : f ≤ g) :
    hn (aug ν R h s z f) ≤ hn (aug ν R h s w g) := by
  apply (H.aug_cost ..).hn_le (H.aug_cost ..)
  intro x y
  have he := H.reward_mono_diff s hz hf (show y ≤ x ⊔ y from le_sup_right)
  have hg := (H.aug_bt s z f).submod x y
  rw [aug, aug, aug, aug, add_add_add_comm, add_add_add_comm (h x),
    ← WithTop.coe_add, ← WithTop.coe_add, WT.le_slide, add_assoc,
    ← WithTop.coe_add] at hg ⊢
  exact (add_le_add le_rfl (WithTop.coe_le_coe.mpr (by linarith))).trans hg

lemma hn_anchor (t : ι → ℝ) (b : ℝ) :
    hn (aug ν R h s (fun i => AR.anchor (t i)) (AR.anchor b)) =
      AR.anchor (b + ∑ i ∈ s, ν i * t i) := by
  simpa only [aug_zero ν H.isSolar, H.toGoodHeight.hn_zero, AR.anchor, Pi.zero_apply]
    using H.hn_shift s 0 0 t b

lemma hn_inCap {l u : ι → ℝ} {a b : ℝ}
    (hz : ∀ i ∈ s, InCap (l i) (u i) (z i)) (hf : InCap a b f) :
    InCap (a + ∑ i ∈ s, ν i * l i) (b + ∑ i ∈ s, ν i * u i) (hn (aug ν R h s z f)) :=
  ⟨(H.hn_anchor ..).ge.trans (H.hn_mono s (fun i hi => (hz i hi).1) hf.1),
    (H.hn_anchor s u b).symm.ge.trans' (H.hn_mono s (fun i hi => (hz i hi).2) hf.2)⟩

end Arithmetic

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARArithmetic

/- C03.StageRef.Basic -/
noncomputable section FromC03StageRefBasic

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage
open AR Web Finset Filter
open scoped BigOperators

variable {P : Type} {ν : P → ℝ}
variable {S : Stage ν} {A B : S.F}
variable {z : S.Ref A} {w : S.Ref B}

theorem Valid.eventually_zero (h : S.Valid z) : ∀ᶠ v in cofinite, z v = 0 := h.finite

@[simp] theorem valid_zero (S : Stage ν) {A : S.F} : S.Valid (0 : S.Ref A) where
  finite := by simp
  cap _ := capped_zero

theorem Valid.act (h : S.Valid z) (g : (Frame.Gate _ A B)) : S.Valid (fun v => (Web.act _ g (z v))) where
  finite := show (∀ᶠ v in cofinite, (Web.act _ g (z v)) = 0) from
    h.eventually_zero.mono fun v hv => by simp [hv]
  cap v := (h.cap v).gact g

theorem Valid.ten (h : S.Valid z) (k : S.Valid w) :
    S.Valid (fun v => (Web.ten _ (z v) (w v))) where
  finite := show (∀ᶠ v in cofinite, (Web.ten _ (z v) (w v)) = 0) from
    (h.eventually_zero.and k.eventually_zero).mono fun v hv => by simp [hv.1, hv.2]
  cap v := (h.cap v).gten (k.cap v)

theorem Valid.mix {I : Slots} {z : S.Ref ((Frame.box _ (S.F.copy I) A))} (h : S.Valid z)
    (g : I.GLQ) : S.Valid (fun v => mix I g (z v)) where
  finite := show (∀ᶠ v in cofinite, G.mix I g (z v) = 0) from
    h.eventually_zero.mono fun v hv => by simp [hv]
  cap v := by
    obtain ⟨a, b, hlo, hhi⟩ := h.cap v
    refine ⟨a, b, ?_, ?_⟩ <;> rw [← mix_anchor I g] <;> simpa only [mix_le_iff]

theorem valid_stack (I : Slots) {z : I → S.Ref A} (h : ∀ i, S.Valid (z i)) :
    S.Valid (fun v => stack I (fun i => z i v)) where
  finite := show (∀ᶠ v in cofinite, stack I (fun i => z i v) = 0) from
    (eventually_all.mpr fun i => (h i).eventually_zero).mono fun v hv => by simp [hv]
  cap v := by
    obtain ⟨t, ht⟩ := (eventually_all.mpr fun i => ((h i).cap v).eventually).exists
    exact (inCap_stack I ht).capped

theorem Valid.shift (h : S.Valid z) {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0}) :
    S.Valid (fun v => shift (z v) (t v)) where
  finite := by
    change ∀ᶠ v in cofinite, AR.shift (z v) (t v) = 0
    filter_upwards [h.eventually_zero, show ∀ᶠ v in cofinite, t v = 0 from ht] with v hv hv'
    simp [hv, hv']
  cap v := (h.cap v).shift _

theorem Valid.supp (h : S.Valid z) :
    ∀ᶠ s : Finset P in atTop, ∀ v ∉ s, z v = 0 := by
  classical
  filter_upwards [eventually_ge_atTop h.finite.toFinset] with s hs v hv
  by_contra hc
  exact hv (hs (h.finite.mem_toFinset.mpr hc))

variable (S)

theorem prize_eq {s : Finset P} (hz : ∀ v ∉ s, z v = 0) (x : S.X A) :
    S.prize z x = ∑ v ∈ s, ν v * charge (S.R v) x (z v) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  by_contra e
  exact hv (by dsimp only; rw [hz v e, (S.solar v).charge_zero_right, mul_zero])

theorem vol_eq {s : Finset P} (hz : ∀ v ∉ s, z v = 0) :
    S.vol z = ∑ v ∈ s, ν v * len (z v) := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  by_contra e
  exact hv (by simp [hz v e])

variable {S}

theorem Valid.prize (h : S.Valid z) :
    ∀ᶠ s : Finset P in atTop, ∀ x, S.prize z x = ∑ v ∈ s, ν v * charge (S.R v) x (z v) :=
  h.supp.mono fun _ hs => S.prize_eq hs

theorem Valid.vol (h : S.Valid z) :
    ∀ᶠ s : Finset P in atTop, S.vol z = ∑ v ∈ s, ν v * len (z v) :=
  h.supp.mono fun _ hs => S.vol_eq hs

variable (S)

@[simp] theorem vol_zero : S.vol (0 : S.Ref A) = 0 := by simp [vol]

@[simp] theorem prize_zero (x : S.X A) : S.prize 0 x = 0 := by
  simp [prize, fun v => (S.solar (A := A) v).charge_zero_right]

@[simp] theorem prize_at_zero (z : S.Ref A) : S.prize z 0 = 0 := by
  simp [prize, fun v => (S.solar (A := A) v).charge_zero_left]

theorem prize_act (g : (Frame.Gate _ A B)) (z : S.Ref A) (x) :
    S.prize (fun v => (Web.act _ g (z v))) ((Web.act _ g x)) = S.prize z x := by
  simp only [prize, Bare.charge_act]

theorem prize_mix (I : Slots) (g : I.GLQ) (z : S.Ref ((Frame.box _ (S.F.copy I) A))) (x) :
    S.prize (fun v => mix I g (z v)) (mix I g x) = S.prize z x := by
  simp only [prize, Bare.charge_mix]

theorem prize_stack (I : Slots) {z : I → S.Ref A} (h : ∀ i, S.Valid (z i))
    (x : I → S.X A) :
    S.prize (fun v => stack I (fun i => z i v)) (stack I x) =
      𝔼 i, S.prize (z i) (x i) := by
  classical
  obtain ⟨s, hs, hs'⟩ := ((valid_stack I h).prize.and
    (eventually_all.mpr fun i => (h i).prize)).exists
  simp only [hs, hs', Bare.charge_stack, expect_sum_comm, ← mul_expect]

theorem prize_ten (hz : S.Valid z) (hw : S.Valid w) (x : S.X A) (y : S.X B) :
    S.prize (fun v => (Web.ten _ (z v) (w v))) ((Web.ten _ x y)) =
      S.prize z x + S.prize w y + len x * S.vol w + len y * S.vol z := by
  classical
  obtain ⟨s, hs, sz, sw⟩ := ((hz.ten hw).prize.and (hz.supp.and hw.supp)).exists
  rw [hs, S.prize_eq sz, S.prize_eq sw, S.vol_eq sw, S.vol_eq sz, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [Bare.charge_ten]
  ring

theorem vol_ten (hz : S.Valid z) (hw : S.Valid w) :
    S.vol (fun v => (Web.ten _ (z v) (w v))) = S.vol z + S.vol w := by
  classical
  obtain ⟨s, hs, sz, sw⟩ := ((hz.ten hw).vol.and (hz.vol.and hw.vol)).exists
  simp only [hs, sz, sw, len_ten, mul_add, sum_add_distrib]

theorem prize_shift (hz : S.Valid z) (x : S.X A) (t : ℝ) :
    S.prize z (shift x t) = S.prize z x + t * S.vol z := by
  classical
  obtain ⟨s, hs, hs'⟩ := (hz.prize.and hz.vol).exists
  rw [hs, hs, hs', mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [(S.solar v).charge_shift_left]
  ring

theorem prize_anchor (hz : S.Valid z) (t : ℝ) :
    S.prize z (anchor t) = t * S.vol z := by
  rw [anchor, S.prize_shift hz, prize_at_zero, zero_add]

theorem prize_dil (hz : S.Valid z) (x : S.X A) {t : ℝ} (ht : 0 ≤ t) :
    S.prize z (dil t x) = t * S.prize z x := by
  classical
  obtain ⟨s, hs⟩ := hz.prize.exists
  rw [hs, hs, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [(S.solar v).charge_dil ht, mul_left_comm]

theorem prize_shift_ref (hz : S.Valid z) {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (x : S.X A) :
    S.prize (fun v => shift (z v) (t v)) x =
      S.prize z x + (∑ᶠ v, ν v * t v) * len x := by
  classical
  obtain ⟨s, hs, hs', hs''⟩ :=
    ((hz.shift ht).prize.and (hz.prize.and (eventually_ge_atTop ht.toFinset))).exists
  rw [hs, hs', finsum_eq_sum_of_support_subset (s := s), sum_mul, ← sum_add_distrib]
  · apply sum_congr rfl
    intro v _
    rw [(S.solar v).charge_shift_right]
    ring
  · intro v hv
    apply hs''
    apply ht.mem_toFinset.mpr
    exact right_ne_zero_of_mul hv

theorem prize_inc {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x y : S.X A} (h : x ≤ y) :
    S.prize u x - S.prize z x ≤ S.prize u y - S.prize z y := by
  classical
  obtain ⟨s, hs, hs'⟩ := (hz.prize.and hu.prize).exists
  simp only [hs, hs', ← sum_sub_distrib, ← mul_sub]
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (S.pos v).le
  linarith only [(S.arith.ordered v).charge_mono_diff h (hle v)]

theorem prize_mono {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x : S.X A} (h : 0 ≤ x) : S.prize z x ≤ S.prize u x := by
  simpa using S.prize_inc hz hu hle h

theorem prize_sub_le (hz : S.Valid z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : S.X A, S.prize z x - S.prize z y ≤ C * dist x y := by
  classical
  obtain ⟨s, hs⟩ := hz.prize.exists
  refine ⟨∑ v ∈ s, ν v * size (z v), sum_nonneg fun v _ =>
    mul_nonneg (S.pos v).le (size_nonneg _), ?_⟩
  intro x y
  rw [hs, hs, ← sum_sub_distrib, sum_mul]
  apply sum_le_sum
  intro v _
  rw [← mul_sub, mul_assoc, mul_comm (size _)]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mp ((S.solar v).abs_charge_sub_left ..)).2 (S.pos v).le

def expense (z : S.Ref A) (x : S.X A) : WithTop ℝ :=
  S.h x + ↑(- S.prize z x : ℝ)

theorem expense_cost (hz : S.Valid z) : BTCost (S.expense z) := by
  classical
  obtain ⟨s, hs⟩ := hz.prize.exists
  have : S.expense z = aug ν S.R S.h s z 0 := by
    funext x
    rw [expense, aug_zero_ref, hs]
  rw [this]
  exact S.arith.aug_bt ..

@[simp] theorem expense_top {x} :
    S.expense z x = ⊤ ↔ S.h x = ⊤ := by simp [expense]

theorem expense_eq {x} (h : S.h x ≠ ⊤) :
    S.expense z x = ↑(- S.val z x : ℝ) := by
  rw [expense, val, neg_sub, sub_eq_add_neg, WithTop.coe_add]
  congr 1
  cases e : S.h x with
  | top => contradiction
  | coe => rfl

theorem expense_le {x} {t : ℝ} :
    S.expense z x ≤ ↑(-t : ℝ) ↔ S.h x ≠ ⊤ ∧ t ≤ S.val z x := by
  by_cases h : S.h x = ⊤
  · simp [expense, h]
  rw [S.expense_eq h, WithTop.coe_le_coe, neg_le_neg_iff, and_iff_right h]

theorem h_inf_sup_finite {x y : S.X A} (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.h (x ⊓ y) ≠ ⊤ ∧ S.h (x ⊔ y) ≠ ⊤ := by
  have := (S.h_submod x y).trans_lt (show _ < ⊤ from lt_top_iff_ne_top.mpr (by simp [hx, hy]))
  simpa [lt_top_iff_ne_top] using this

theorem val_supermod (hz : S.Valid z) {x y} (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.val z x + S.val z y ≤ S.val z (x ⊓ y) + S.val z (x ⊔ y) := by
  obtain ⟨hi, hs⟩ := S.h_inf_sup_finite hx hy
  have := (S.expense_cost hz).submod x y
  rw [S.expense_eq hx, S.expense_eq hy, S.expense_eq hi, S.expense_eq hs,
    ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at this
  linarith only [this]

@[simp] theorem val_at_zero (z : S.Ref A) : S.val z 0 = 0 := by
  simp [val, show S.h (0 : S.X A) = 0 from S.h_zero]

theorem val_anchor (hz : S.Valid z) (t : ℝ) :
    S.val z (anchor t) = t * S.vol z := by simp [val, S.prize_anchor hz, h_anchor]

theorem val_le_prize (z : S.Ref A) (x : S.X A) :
    S.val z x ≤ S.prize z x := by
  rw [val, sub_le_self_iff]
  have := S.h_nonneg x
  cases e : S.h x with
  | top => exact le_refl _
  | coe a =>
    rw [e] at this
    exact WithTop.coe_le_coe.mp this

theorem val_zero_nonpos (x : S.X A) : S.val 0 x ≤ 0 := by
  simpa using S.val_le_prize 0 x

theorem val_act (g : (Frame.Gate _ A B)) (z : S.Ref A) (x) :
    S.val (fun v => (Web.act _ g (z v))) ((Web.act _ g x)) = S.val z x := by rw [val, val, prize_act, h_act]

theorem val_mix (I : Slots) (g : I.GLQ) (z : S.Ref ((Frame.box _ (S.F.copy I) A))) (x) :
    S.val (fun v => mix I g (z v)) (mix I g x) = S.val z x := by rw [val, val, prize_mix, h_mix]

theorem val_ten (hz : S.Valid z) (hw : S.Valid w) {x} {y}
    (hx : S.h x ≠ ⊤) (hy : S.h y ≠ ⊤) :
    S.val (fun v => (Web.ten _ (z v) (w v))) ((Web.ten _ x y)) =
      S.val z x + S.val w y + len x * S.vol w + len y * S.vol z := by
  rw [val, S.prize_ten hz hw, S.h_ten, val, val]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hx
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hy
  rw [← ha, ← hb, ← WithTop.coe_add]
  simp only [WithTop.untopD_coe]
  ring

theorem val_stack (I : Slots) {z : I → S.Ref A} (h : ∀ i, S.Valid (z i))
    {x : I → S.X A} (hx : ∀ i, S.h (x i) ≠ ⊤) :
    S.val (fun v => stack I (fun i => z i v)) (stack I x) =
      𝔼 i, S.val (z i) (x i) := by
  choose a ha using fun i => WithTop.ne_top_iff_exists.mp (hx i)
  simp only [val, S.prize_stack I h, S.h_stack, ← ha, expect_sub_distrib,
    ← WithTop.coe_sum, ← WithTop.coe_mul, WithTop.untopD_coe]
  rw [Fintype.expect_eq_sum_div_card a, div_eq_inv_mul]

theorem val_shift (hz : S.Valid z) (x : S.X A) (t : ℝ) :
    S.val z (shift x t) = S.val z x + t * S.vol z := by
  rw [val, val, S.prize_shift hz, S.h_shift]
  ring

theorem val_shift_ref (hz : S.Valid z) {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (x : S.X A) :
    S.val (fun v => shift (z v) (t v)) x =
      S.val z x + (∑ᶠ v, ν v * t v) * len x := by
  rw [val, val, S.prize_shift_ref hz ht]
  ring

theorem val_inc {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x y : S.X A} (h : x ≤ y) :
    S.val u x - S.val z x ≤ S.val u y - S.val z y := by
  simpa [val] using S.prize_inc hz hu hle h

theorem val_mono {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u) (hle : z ≤ u)
    {x : S.X A} (h : 0 ≤ x) : S.val z x ≤ S.val u x := by
  simpa using S.val_inc hz hu hle h

theorem val_inc_le {u : S.Ref A} (hz : S.Valid z) (hu : S.Valid u)
    {t : P → ℝ} (ht : Set.Finite {v | t v ≠ 0})
    (hle : ∀ v, u v ≤ shift (z v) (t v))
    {x y : S.X A} (h : x ≤ y) :
    S.val u y - S.val z y - (S.val u x - S.val z x) ≤
      (∑ᶠ v, ν v * t v) * (len y - len x) := by
  have := S.val_inc hu (hz.shift ht) hle h
  rw [S.val_shift_ref hz ht, S.val_shift_ref hz ht] at this
  linarith only [this]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage

end
end
end FromC03StageRefBasic

/- HW.AR.Calibrate -/
noncomputable section FromHWARCalibrate

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

lemma BTCost.cut_value {X : Type*} [Flags X] [CutTheory X]
    {f : X → WithTop ℝ} (hf : BTCost f) (t : ℝ) :
    f (ind (cut (hn f) t)) = ↑(-pair (ind (cut (hn f) t)) (hn f) : ℝ) :=
  hf.isClosed_calibrated.mem_of_tendsto (tendsto_clip_cut _ _)
    (.of_forall fun _ => hf.calibrated_clip
      (hf.calibrated_shift (hf.calibrated_dil hf.calibrated_hn _) _) _ _)

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARCalibrate
