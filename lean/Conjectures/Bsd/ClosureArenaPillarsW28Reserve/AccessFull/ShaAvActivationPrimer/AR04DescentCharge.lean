import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR03EnlargeSeed
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A06cMaskRegularFullFixed

/- Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaAV/SF Arch/DescentData, Descent, Charge and Proof.
   Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.PriceFixed Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShaAvJetsComplete.ArchExt
open Conjectures.Bsd.ShaAvActivationPrimer


open Conjectures.Bsd.ShaAccessExact.SceneVExact (warp)
open Conjectures.Bsd.ShaAvActivationPrimer.Mesh (r0 tilt)
local instance arNF4 {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance arGal4 {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

lemma scale_L_power (u : ParamV) {c ε : ℝ} (he : 1e-4 ≤ ε) (hc : c ≤ 1e90) :
    c ≤ u.L ^ ε := by
  have h := Real.rpow_le_rpow (Real.exp_pos _).le (pExp_le_L u.base) (show 0 ≤ ε by linarith)
  rw [← Real.exp_mul] at h
  exact le_trans (by linarith [Real.add_one_le_exp (1e100 * ε)]) h

open Conjectures.Bsd.ShaWearFixed Conjectures.Bsd.ShaAvSfRestV1.ArchAct in
lemma L_le_power_P (u : ParamV) {n : ℕ} (hn : 1 ≤ n) : u.L ≤ u.P ^ n := by
  have hx : u.X ≤ u.P := by
    simpa using param_X_pow_le_P u (m := 1) (by decide)
  exact ((L_le_X u).trans hx).trans (le_self_pow₀ (ShaAvActivationPrimer.one_le_P u) (by omega))

lemma tenth_le_L (u : ParamV) : 10 * u.L ^ (0.1 : ℝ) ≤ u.L := by
  have h := mul_le_mul_of_nonneg_right
    (scale_L_power u (ε := 0.9) (c := 10) (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos (pL_pos_V u) (0.1 : ℝ)).le
  rwa [← Real.rpow_add (pL_pos_V u), show (0.9:ℝ) + 0.1 = 1 by norm_num, Real.rpow_one] at h

lemma fog_formula (u : ParamV) : fogV u = 1 / u.L ^ (0.1:ℝ) := by
  rw [fogV, show (1:ℝ)/10 = 0.1 by norm_num]


def fundV (u : ParamV) (s : ℝ) := s * u.L ^ 4
def mistV (u : ParamV) := 1 / u.L ^ (1/4 : ℝ)
def tolV (u : ParamV) := 1 / u.P ^ (20 * Param.A)
def fullV (u : ParamV) := tilt (rowsV u)
def halfV (u : ParamV) : Fin (rowsV u) → ℝ := (1/2 : ℝ) • fullV u

lemma fund_posV (u : ParamV) {s : ℝ} (hs : 0 < s) : 0 < fundV u s :=
  mul_pos hs (pow_pos (pL_pos_V u) _)

lemma pow_P_posV (u : ParamV) (n : ℕ) : 0 < u.P ^ n :=
  zero_lt_one.trans_le (one_le_pow₀ (ShaAvActivationPrimer.one_le_P u))

lemma inv_P_posV (u : ParamV) (n : ℕ) : 0 < 1 / u.P ^ n :=
  one_div_pos.mpr (pow_P_posV u n)

lemma inv_P_le_oneV (u : ParamV) (n : ℕ) : 1 / u.P ^ n ≤ 1 :=
  (div_le_one (pow_P_posV u n)).mpr (one_le_pow₀ (ShaAvActivationPrimer.one_le_P u))

lemma tol_posV (u : ParamV) : 0 < tolV u := by
  unfold tolV
  generalize 20 * Param.A = n
  exact inv_P_posV u n

lemma tol_le_oneV (u : ParamV) : tolV u ≤ 1 :=
  inv_P_le_oneV u _

lemma mist_posV (u : ParamV) : 0 < mistV u :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (pL_pos_V u) _)

lemma fog_posV (u : ParamV) : 0 < fogV u :=
  one_div_pos.mpr (Real.rpow_pos_of_pos (pL_pos_V u) _)

lemma fog_le_oneV (u : ParamV) : fogV u ≤ 1 :=
  (div_le_one (Real.rpow_pos_of_pos (pL_pos_V u) _)).mpr
    (scale_L_power u (by norm_num) (by norm_num))

lemma mist_budgetV (u : ParamV) : 10 * mistV u ≤ fogV u := by
  rw [mistV, fog_formula, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (Real.rpow_pos_of_pos (pL_pos_V u) _) (Real.rpow_pos_of_pos (pL_pos_V u) _),
    one_mul]
  have h := mul_le_mul_of_nonneg_right
    (scale_L_power u (ε := 0.15) (c := 10) (by norm_num) (by norm_num))
    (Real.rpow_pos_of_pos (pL_pos_V u) (0.1:ℝ)).le
  rwa [← Real.rpow_add (pL_pos_V u), show (0.15:ℝ) + 0.1 = 1/4 by norm_num] at h

lemma tol_le_mist_sqV (u : ParamV) : tolV u ≤ mistV u ^ 2 := by
  rw [tolV, mistV, div_pow, one_pow, ← Real.rpow_mul_natCast (pL_pos_V u).le]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (pL_pos_V u) _)
    ((Real.rpow_le_self_of_one_le (Conjectures.Bsd.ShaAvJetsComplete.ArchExt.one_le_L u) (by norm_num)).trans
      (L_le_power_P u (by decide)))

lemma objective_budgetV (u : ParamV) :
    5 * mistV u ^ 2 + tolV u ≤ (fogV u / 2) ^ 2 := by
  have he := pow_le_pow_left₀ (mul_nonneg (by norm_num) (mist_posV u).le) (mist_budgetV u) 2
  linarith only [he, tol_le_mist_sqV u, sq_nonneg (mistV u)]

lemma large_powerV (u : ParamV) {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1e100) :
    a ≤ u.P ^ n := (largeL u ha).trans (L_le_power_P u hn)

private lemma motion_rational {x a t k p : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (h₁ : 4 * (x + r0 + t/2 + 2) ≤ k) (he : t * k = (1 / p) ^ 2)
    (hm : a ^ 2 ≤ 4 * (t * (x + r0 + t/2) + 2 * t)) :
    a ≤ 1 / p := by
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht
  rw [he] at h₂
  have h₃ : a ^ 2 ≤ (1 / p) ^ 2 := hm.trans (by linarith only [h₂])
  exact le_of_sq_le_sq h₃ (one_div_nonneg.mpr hp.le)

private lemma motion_powers (u : ParamV) (n k : ℕ) :
    1 / u.P ^ (n * 2 + k) * u.P ^ k = (1 / u.P ^ n) ^ 2 := by
  rw [pow_add, pow_mul, div_pow, one_pow, ← div_div, div_mul_cancel₀ _ (pow_P_posV u k).ne']

lemma movement_budgetV (u : ParamV) {x a : ℝ} (hd : x ≤ fogV u / 2)
    (hm : a ^ 2 ≤ 4 * (tolV u * (x + r0 + tolV u/2) + 2 * tolV u)) :
    a ≤ 1 / u.P ^ (9 * Param.A) := by
  have h₁ : 4 * (x + r0 + tolV u/2 + 2) ≤ u.P ^ (2 * Param.A) := by
    refine le_trans ?_ (large_powerV u (by decide) (a := 1e30) (by norm_num))
    unfold r0 Mesh.C0
    linarith only [hd, fog_le_oneV u, tol_le_oneV u]
  have he : tolV u * u.P ^ (2 * Param.A) = (1 / u.P ^ (9 * Param.A)) ^ 2 := by
    unfold tolV
    rw [show 20 * Param.A = 9 * Param.A * 2 + 2 * Param.A by decide]
    exact motion_powers u _ _
  generalize ep : u.P ^ (9 * Param.A) = p at he ⊢
  have ht : 0 ≤ tolV u := by
    unfold tolV
    generalize 20 * Param.A = n
    exact (inv_P_posV u n).le
  have hpa : 0 < p := by
    subst p
    generalize 9 * Param.A = n
    exact pow_P_posV u n
  exact motion_rational ht hpa h₁ he hm

private lemma transfer_rational {m k p q N M : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hk : 1 + 2 * (r0 + r0) ≤ k) (he : p = k * q)
    (hm : m ≤ 1 / p) (h₁ : p ≤ N) (h₂ : p ≤ M) :
    m + 2 * (r0 / N + r0 / M) ≤ 1 / q := by
  have hr : 0 ≤ r0 := by norm_num [r0, Mesh.C0]
  refine (add_le_add hm (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_left hr hp h₁) (div_le_div_of_nonneg_left hr hp h₂))
    (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [← add_div, ← mul_div_assoc, ← add_div, div_le_div_iff₀ hp hq, he, one_mul]
  exact mul_le_mul_of_nonneg_right hk hq.le

lemma transfer_budgetV (u : ParamV) {N : ℕ} (hN : u.P ^ (100 * Param.A) ≤ (N : ℝ))
    {m : ℝ} (hm : m ≤ 1 / u.P ^ (9 * Param.A)) :
    m + 2 * (r0 / N + r0 / rowsV u) ≤ 1 / u.P ^ (8 * Param.A) := by
  have h := ShaAvActivationPrimer.one_le_P u
  have h₁ : u.P ^ (9 * Param.A) ≤ (N : ℝ) :=
    (pow_le_pow_right₀ h (by decide : 9 * Param.A ≤ 100 * Param.A)).trans hN
  have h₂ : u.P ^ (9 * Param.A) ≤ (rowsV u : ℝ) :=
    (pow_le_pow_right₀ h (by decide : 9 * Param.A ≤ 45 * Param.A)).trans (rows_boundsV u).1
  have hk : 1 + 2 * (r0 + r0) ≤ u.P ^ Param.A :=
    large_powerV u (by decide) (by norm_num [r0, Mesh.C0])
  have he : u.P ^ (9 * Param.A) = u.P ^ Param.A * u.P ^ (8 * Param.A) := by
    rw [← pow_add, show 9 * Param.A = Param.A + 8 * Param.A by decide]
  generalize 9 * Param.A = i at h₁ h₂ he hm
  generalize 8 * Param.A = j at he ⊢
  exact transfer_rational (pow_P_posV u i) (pow_P_posV u j) hk he hm h₁ h₂

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script}
  (t : TapeFull S) (m : Meter (F t.Cut)) {s : ℝ} (W : WorkshopV D s)

structure StartV (Y Y₀ : F t.Cut) : Prop where
  candidate : Candidate t m W.port Y₀
  close : dist Y₀ (clip Y (-C0) C0) ≤ mistV u
  spread_le : spread t.ht Y₀ ≤ fundV u s * mistV u ^ 2

variable {t m W} {Y Y₀ X z : F t.Cut}

lemma start_objV (a : StartV t m W Y Y₀) (b : dist X (clip Y (-C0) C0) ≤ mistV u) :
    objective t (fundV u s) X Y₀ ≤ 5 * mistV u ^ 2 := by
  have hd : dist Y₀ X ≤ mistV u + mistV u :=
    (dist_triangle_right ..).trans (add_le_add a.close b)
  unfold objective
  have hs : spread t.ht Y₀ / fundV u s ≤ mistV u ^ 2 := by
    rw [div_le_iff₀ (fund_posV u W.pos), mul_comm]
    exact a.spread_le
  exact (add_le_add (pow_le_pow_left₀ dist_nonneg hd 2) hs).trans_eq (by ring)

lemma objective_controlV (a : StartV t m W Y Y₀) (b : dist X (clip Y (-C0) C0) ≤ mistV u)
    (nonneg : 0 ≤ spread t.ht z)
    (hmin : ∀ y, Candidate t m W.port y →
      objective t (fundV u s) X z ≤ objective t (fundV u s) X y + tolV u) :
    dist z X ≤ fogV u / 2 ∧ dist z (clip Y (-C0) C0) ≤ fogV u ∧
      spread t.ht z ≤ s * u.L ^ 4 := by
  have hc := fund_posV u W.pos
  have hz := ((hmin _ a.candidate).trans
    (add_le_add (start_objV a b) le_rfl)).trans (objective_budgetV u)
  have hd : dist z X ≤ fogV u / 2 :=
    le_of_sq_le_sq ((le_add_of_nonneg_right (div_nonneg nonneg hc.le)).trans hz)
      (half_pos (fog_posV u)).le
  refine ⟨hd, (dist_triangle _ X _).trans ((add_le_add hd b).trans ?_), ?_⟩
  · linarith only [mist_budgetV u, mist_posV u]
  · have he : spread t.ht z / fundV u s ≤ 1 :=
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hz).trans
        (pow_le_one₀ (half_pos (fog_posV u)).le (by linarith only [fog_le_oneV u]))
    exact (div_le_one hc).mp he

lemma movement_sqV {y R : F t.Cut} {a : ℝ}
    (hy : Candidate t m W.port y)
    (he : dist y X ^ 2 + 2 * (1 - 1/2) * (pair y R - pair z R) + a ^ 2 / 4 ≤
      dist z X ^ 2 + tolV u * (dist z X + r0 + tolV u/2))
    (charge : spread t.ht y ≤ spread t.ht z +
      fundV u s * (pair y R - pair z R + tolV u))
    (hmin : ∀ y, Candidate t m W.port y →
      objective t (fundV u s) X z ≤ objective t (fundV u s) X y + tolV u) :
    a ^ 2 ≤ 4 * (tolV u * (dist z X + r0 + tolV u/2) + 2 * tolV u) := by
  have hc : spread t.ht y / fundV u s ≤
      spread t.ht z / fundV u s + (pair y R - pair z R + tolV u) := by
    refine (div_le_div_of_nonneg_right charge (fund_posV u W.pos).le).trans ?_
    rw [add_div, mul_div_cancel_left₀ _ (fund_posV u W.pos).ne']
  specialize hmin _ hy
  unfold objective at hmin
  linarith only [he, hc, hmin]

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

/- The block operations use the direct-sum interface of AU01LowerInterfaceAndExtract,
   adapted from the same revision of ShaFiniteness/Direct. -/
open Filter MeasureTheory Set
open scoped Topology
namespace Conjectures.Bsd.ShaAvActivationPrimer.Blocks
section
variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)
lemma split_iff_len (A : L) : b.Split A ↔ len A = ∑ i, len (b.block i ⊓ A) := by
  refine ⟨Split.len_eq, fun h => ?_⟩
  exact eq_of_len_eq (b.glue_le fun _ => inf_le_right) ((b.len_glue _).trans h.symm)

lemma isClosed_split : IsClosed {A | b.Split A} := by
  simp_rw [split_iff_len]
  apply isClosed_eq continuous_len
  exact continuous_finsetSum _ fun _ _ => continuous_len.comp (continuous_const.inf continuous_id)

/-- Union of blocks. -/
def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

lemma block_le_mask {s : Set ι} {i : ι} (h : i ∈ s) : b.block i ≤ b.mask s :=
  le_iSup₂_of_le i h le_rfl

lemma mask_eq_glue (s : Set ι) [DecidablePred (· ∈ s)] :
    b.mask s = b.glue (fun i => if i ∈ s then ⊤ else ⊥) := by
  unfold mask glue
  apply iSup_congr
  intro i
  by_cases h : i ∈ s <;> simp [h]

@[simp] lemma mask_empty : b.mask ∅ = ⊥ := by simp [mask]
@[simp] lemma mask_univ : b.mask Set.univ = ⊤ := by simp [mask, b.cover]

lemma split_mask (s : Set ι) : b.Split (b.mask s) := by classical rw [mask_eq_glue]; apply split_glue

lemma block_inf_mask (s : Set ι) (i : ι) [Decidable (i ∈ s)] :
    b.block i ⊓ b.mask s = if i ∈ s then b.block i else ⊥ := by
  classical
  rw [mask_eq_glue, block_inf_glue]
  by_cases i ∈ s <;> simp [*]

@[simp] lemma mask_singleton (i : ι) : b.mask {i} = b.block i := by simp [mask]

lemma mono_mask : Monotone b.mask := fun _ _ h => iSup₂_le fun _ hi => b.block_le_mask (h hi)

lemma mask_union (s t : Set ι) : b.mask (s ∪ t) = b.mask s ⊔ b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h => h.elim (fun hs => le_sup_of_le_left (b.block_le_mask hs))
      (fun ht => le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (b.mono_mask Set.subset_union_left) (b.mono_mask Set.subset_union_right))

lemma mask_inter (s t : Set ι) : b.mask (s ∩ t) = b.mask s ⊓ b.mask t := by
  classical
  simp_rw [b.mask_eq_glue, glue_inf]
  congr; funext i
  by_cases i ∈ s <;> by_cases i ∈ t <;> simp [*]

lemma len_mask (s : Set ι) [DecidablePred (· ∈ s)] :
    len (b.mask s) = ∑ i, if i ∈ s then len (b.block i) else 0 := by
  rw [(b.split_mask _).len_eq]
  simp [block_inf_mask, apply_ite len, len_bot]

lemma mask_inf_split {A : L} (h : b.Split A) (s : Set ι) :
    b.mask s ⊓ A = ⨆ i ∈ s, b.block i ⊓ A := by
  classical
  rw [mask_eq_glue, ← h, glue_inf, h]
  unfold glue
  exact iSup_congr fun i => by by_cases i ∈ s <;> simp [*]

section Grade
variable [LinearOrder ι]

/-- Grade according to increasing index (small indices are subobjects). -/
def grade (A : L) : L := b.glue fun i => b.mask (Set.Iio i) ⊔ A

lemma split_grade (A : L) : b.Split (b.grade A) := b.split_glue _

lemma block_inf_grade (i : ι) (A : L) :
    b.block i ⊓ b.grade A = b.block i ⊓ (b.mask (Set.Iio i) ⊔ A) :=
  b.block_inf_glue _ _

lemma mono_grade : Monotone b.grade :=
  fun _ _ h => b.mono_glue fun _ => sup_le_sup_left h _

lemma Split.grade {b : Blocks L ι} {A : L} (h : b.Split A) : b.grade A = A := by
  apply (b.split_grade A).ext h
  intro i
  rw [block_inf_grade, (b.split_mask _).block_inf_sup h, block_inf_mask]
  simp

lemma sum_prefix_diff (f : Set ι → ℝ) :
    ∑ i, (f (Set.Iic i) - f (Set.Iio i)) = f Set.univ - f ∅ := by
  suffices ∀ (s : Finset ι), IsLowerSet (s : Set ι) →
      ∑ i ∈ s, (f (Set.Iic i) - f (Set.Iio i)) = f s - f ∅ by
    simpa using this Finset.univ (by simp [IsLowerSet])
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro h
    have hic : Set.Iic a = (insert a s : Finset ι) := by
      apply Set.Subset.antisymm
      · exact fun _ hi => h hi (Finset.mem_insert_self ..)
      · rintro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_rfl
        · exact (hlt i hi).le
    have hio : Set.Iio a = (s : Set ι) := by
      apply Set.Subset.antisymm
      · rintro i (hi : i < a)
        exact (Finset.mem_insert.mp (hic.le hi.le)).resolve_left hi.ne
      · exact fun i hi => hlt i hi
    rw [Finset.sum_insert (fun ha => (hlt a ha).false), ih (by rw [← hio]; exact IsLowerSet.Iio _),
      hic, hio]
    ring


lemma mask_Iic (i : ι) : b.mask (Set.Iic i) = b.block i ⊔ b.mask (Set.Iio i) := by
  rw [← b.mask_singleton i, ← b.mask_union]
  congr
  ext
  simp [le_iff_eq_or_lt]

lemma len_grade (A : L) : len (b.grade A) = len A := by
  have h (i : ι) :
      len (b.block i ⊓ (b.mask (Set.Iio i) ⊔ A)) =
        len (b.block i) - (len (b.mask (Set.Iic i) ⊔ A) - len (b.mask (Set.Iio i) ⊔ A)) := by
    rw [mask_Iic, sup_assoc]
    linarith [len_val (b.block i) (b.mask (Set.Iio i) ⊔ A)]
  rw [grade, len_glue]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, b.mass, sum_prefix_diff (fun s => len (b.mask s ⊔ A))]
  simp [len_top]

lemma gap_grade (A B : L) : gap (b.grade A) (b.grade B) ≤ gap A B := by
  rw [AR.gap_eq, AR.gap_eq, len_grade, ← b.len_grade (A ⊓ B)]
  exact sub_le_sub_left (len_mono (le_inf (b.mono_grade inf_le_left) (b.mono_grade inf_le_right))) _
end Grade

end
section
variable {L : Type 1} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι)
variable [FlagTheory.{1}]
def grF [LinearOrder ι] (x : F L) : F L := pushF b.grade x
lemma cut_flag (s : ι → ℝ) (t : ℝ) : cut (b.flag s) t = b.mask {i | t ≤ s i} := by
  classical
  simp [flag, cut_mix, cut_anchor', mask_eq_glue]

lemma cut_add (x : F L) (s : ι → ℝ) (t : ℝ) :
    cut (b.add x s) t = b.glue fun i => cut x (t - s i) := by
  simp [add, cut_mix, cut_shift]

@[simp] lemma fits_anchor (t : ℝ) : b.Fits (anchor t) := by
  intro _; rw [cut_anchor']; split <;> simp

@[simp] lemma fits_zero : b.Fits 0 := by
  intro _; rw [cut_zero]; split <;> simp

lemma Fits.ext {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (h : ∀ i t, b.block i ⊓ cut x t = b.block i ⊓ cut y t) : x = y :=
  cut_ext' fun t => (hx t).ext (hy t) fun i => h i t

lemma Fits.shift {b : Blocks L ι} {x} (hx : b.Fits x) (s : ℝ) : b.Fits (shift x s) := by
  intro t; rw [cut_shift]; apply hx

lemma mono_mix : Monotone b.mix := by
  intro x y h; apply le_iff_cut.mpr
  intro t; rw [cut_mix, cut_mix]
  exact b.mono_glue fun i => cut_mono' (h i) _

lemma mix_mix (x : ι → ι → F L) :
    b.mix (fun i => b.mix (x i)) = b.mix fun i => x i i := by
  apply (b.fits_mix _).ext (b.fits_mix _)
  intro _ _; simp [cut_mix]

lemma shift_mix (x : ι → F L) (s : ℝ) :
    shift (b.mix x) s = b.mix (fun i => shift (x i) s) := by
  apply cut_ext'; intro _; simp [cut_shift, cut_mix]

lemma add_mix (x : ι → F L) (s : ι → ℝ) :
    b.add (b.mix x) s = b.mix fun i => shift (x i) (s i) := by
  simp [add, shift_mix, mix_mix]

lemma add_add (x : F L) (s t : ι → ℝ) : b.add (b.add x s) t = b.add x (s+t) := by
  unfold add; simp [shift_mix, mix_mix, shift_shift]

lemma Fits.add_zero {b : Blocks L ι} {x} (hx : b.Fits x) : b.add x 0 = x := by
  simp [add, shift_zero_eq, hx.mix_const]

lemma mix_cap {x : ι → F L} {s t : ℝ} (h : ∀ i, InCap s t (x i)) : InCap s t (b.mix x) :=
  ⟨(b.fits_anchor _).mix_const.ge.trans (b.mono_mix fun i => (h i).1),
   (b.mono_mix (fun i => (h i).2)).trans (b.fits_anchor _).mix_const.le⟩

lemma mono_add (s : ι → ℝ) : Monotone (fun x => b.add x s) := by
  intro x y h
  exact b.mono_mix (fun i => (shift_mono (s i)) h)

def piece (i : ι) (x : F L) : F L := by
  classical
  exact b.mix (fun j => if j = i then x else 0)

private lemma piece_zero (i : ι) : b.piece i 0 = 0 := by
  simp only [piece, ite_self]
  exact b.fits_zero.mix_const

private lemma piece_call_cut (i : ι) (x y : F L) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    gap (cut (b.piece i y) t) (cut (shift (b.piece i x) r) t) =
      gap (b.block i ⊓ cut y t) (b.block i ⊓ cut x (t-r)) := by
  classical
  rw [cut_shift]
  unfold piece
  rw [(b.fits_mix _ _).gap_eq (b.fits_mix _ _), Finset.sum_eq_single i]
  · simp [cut_mix, block_inf_glue]
  · intro j _ h
    simp only [cut_mix, block_inf_glue, if_neg h]
    exact gap_eq_zero.mpr (inf_le_inf_left _ (antitone_cut' _ (sub_le_self _ hr)))
  · simp

private lemma call_mix (x y : ι → F L) {r : ℝ} (hr : 0 ≤ r) :
    call (b.mix x) (b.mix y) r = ∑ i, call (b.piece i (x i)) (b.piece i (y i)) r := by
  unfold call
  simp_rw [← integral_gap_cut']
  rw [← integral_finsetSum _ (fun i _ => integrable_gap_cut' _ _)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [b.piece_call_cut _ _ _ hr]
  rw [cut_shift, (b.fits_mix y t).gap_eq (b.fits_mix x (t-r))]
  simp only [cut_mix, block_inf_glue]

private lemma dist_mix (x y : ι → F L) :
    dist (b.mix x) (b.mix y) ^ 2 = ∑ i, dist (b.piece i (x i)) (b.piece i (y i)) ^ 2 := by
  simp_rw [← area_bt', area]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (f := fun i r =>
    call (b.piece i (x i)) (b.piece i (y i)) r + call (b.piece i (y i)) (b.piece i (x i)) r)
    (fun _ _ => (LawTheory.integrableOn_call _ _ 0).add (LawTheory.integrableOn_call _ _ 0))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [b.call_mix _ _ (le_of_lt hr), b.call_mix _ _ (le_of_lt hr), Finset.sum_add_distrib]

private lemma pair_mix (x y : ι → F L) :
    pair (b.mix x) (b.mix y) = ∑ i, pair (b.piece i (x i)) (b.piece i (y i)) := by
  have h (z : ι → F L) : dist (b.mix z) 0 ^ 2 = ∑ i, dist (b.piece i (z i)) 0 ^ 2 := by
    simpa only [piece_zero, b.fits_zero.mix_const] using b.dist_mix z (fun _ => 0)
  simp only [pair, size, h, b.dist_mix, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma pair_piece_anchor (i : ι) (x : F L) (s : ℝ) :
    pair (b.piece i x) (b.piece i (anchor s)) = s * len (b.piece i x) := by
  classical
  rw [← pair_anchor]
  conv_rhs => rw [← (b.fits_anchor s).mix_const]
  change _ = pair (b.mix (fun j => if j = i then x else 0)) _
  rw [pair_mix, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, piece_zero, pair_zero_left]
  · simp

private lemma piece_shift_diff (i : ι) (x y z : F L) (s t : ℝ) :
    dist (b.piece i (shift x s)) (b.piece i (shift z t)) ^ 2 -
      dist (b.piece i (shift y s)) (b.piece i (shift z t)) ^ 2 =
    dist (shift (b.piece i x) s) (shift (b.piece i z) t) ^ 2 -
      dist (shift (b.piece i y) s) (shift (b.piece i z) t) ^ 2 := by
  classical
  conv_rhs => unfold piece
  rw [shift_mix, shift_mix, shift_mix, dist_mix, dist_mix, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma Fits.dist_sq {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y) :
    dist x y ^ 2 = ∑ i, dist (b.piece i x) (b.piece i y) ^ 2 := by
  simpa only [hx.mix_const, hy.mix_const] using b.dist_mix (fun _ => x) (fun _ => y)

lemma Fits.pair_flag {b : Blocks L ι} {x} (hx : b.Fits x) (s : ι → ℝ) :
    pair x (b.flag s) = ∑ i, s i * len (b.piece i x) := by
  simpa only [hx.mix_const, flag, b.pair_piece_anchor] using
    b.pair_mix (fun _ => x) (fun i => anchor (s i))

lemma Fits.dist_sq_add_diff {b : Blocks L ι} {x y z}
    (hx : b.Fits x) (hy : b.Fits y) (hz : b.Fits z) (s : ι → ℝ) (η : ℝ) :
    dist (b.add x s) (b.add z (η • s)) ^ 2 - dist (b.add y s) (b.add z (η • s)) ^ 2 =
      (dist x z ^ 2 - dist y z ^ 2) +
      2 * (1 - η) * (pair x (b.flag s) - pair y (b.flag s)) := by
  rw [add, add, add, b.dist_mix, b.dist_mix, hx.dist_sq hz, hy.dist_sq hz,
    hx.pair_flag, hy.pair_flag]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece_shift_diff, dist_sq_shift_both, dist_sq_shift_both, Pi.smul_apply, smul_eq_mul]
  ring

variable [LinearOrder ι]

lemma grade_grade : Grade 1 b.grade where
  nonneg := zero_le_one
  top := b.split_top.grade
  mono := b.mono_grade
  len_eq _ := by rw [len_grade, one_mul]

lemma cut_grF (x : F L) (t : ℝ) : cut (b.grF x) t = b.grade (cut x t) :=
  push_cut (grade_toPush b.grade_grade) x t

lemma fits_grF (x : F L) : b.Fits (b.grF x) := by
  intro t
  rw [cut_grF]
  apply split_grade

lemma Fits.grF {b : Blocks L ι} {x} (hx : b.Fits x) : b.grF x = x :=
  cut_ext' fun t => (b.cut_grF ..).trans (hx t).grade

lemma dist_sq_grF (x y : F L) : dist (b.grF x) (b.grF y) ^ 2 ≤ dist x y ^ 2 :=
  (push_dist_sq_le (X := F L) (Y := F L) (grade_toPush b.grade_grade) x y).trans_eq (one_mul _)

variable (s : ι → ℝ) (T : F L → F L)

/-- One descent step with offset `s`. -/
def step (x : F L) :=
  b.add (b.grF (halfChord (b.add x s) (T (b.add x s)))) (-s)

lemma fits_step (x : F L) : b.Fits (b.step s T x) := b.fits_add _ _

lemma add_step (x : F L) :
    b.add (b.step s T x) s = b.grF (halfChord (b.add x s) (T (b.add x s))) := by
  rw [step, add_add, neg_add_cancel, (b.fits_grF _).add_zero]

/-- Descent with the comparison offset reduced to `η • s`. -/
lemma step_energy (hT : Isometry T) {x y} (hx : b.Fits x) (hy : b.Fits y) (η : ℝ)
    {ε} (hε : dist (T (b.add y (η • s))) (b.add y (η • s)) ≤ ε) :
    dist (b.step s T x) y ^ 2 +
      2 * (1 - η) * (pair (b.step s T x) (b.flag s) - pair x (b.flag s)) +
      dist (T (b.add x s)) (b.add x s) ^ 2 / 4 ≤
    dist x y ^ 2 + ε * (dist (b.add x s) (b.add y (η • s)) + ε / 2) := by
  have hd := (b.fits_step s T x).dist_sq_add_diff hx hy s η
  rw [add_step] at hd
  set X := b.add x s
  set Y := b.add y (η • s)
  have hg := b.dist_sq_grF (halfChord X (T X)) Y
  rw [show b.grF Y = Y from (b.fits_add _ _).grF, dist_comm (halfChord ..)] at hg
  have hm := hg.trans (half_cn ..)
  rw [dist_comm Y X, dist_comm Y (T X), dist_comm X (T X)] at hm
  have he : dist (T X) Y ≤ dist X Y + ε :=
    (dist_triangle _ (T Y) _).trans (add_le_add (hT.dist_eq ..).le hε)
  linarith only [hd, hm, pow_le_pow_left₀ dist_nonneg he 2]


end
end Conjectures.Bsd.ShaAvActivationPrimer.Blocks

namespace Conjectures.Bsd.ShaAvActivationPrimer.Blocks
variable {L : Type 1} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι)
    [FlagTheory.{1}]

lemma Fits.sup {b : Blocks L ι} {x y} (h : b.Fits x) (k : b.Fits y) : b.Fits (x ⊔ y) := by
  intro r
  rw [cut_sup']
  exact (h r).sup (k r)

lemma Fits.inf {b : Blocks L ι} {x y} (h : b.Fits x) (k : b.Fits y) : b.Fits (x ⊓ y) := by
  intro r
  rw [cut_inf']
  exact (h r).inf (k r)

lemma Fits.add_sup {b : Blocks L ι} {x y} (h : b.Fits x) (k : b.Fits y) (s : ι → ℝ) :
    b.add (x ⊔ y) s = b.add x s ⊔ b.add y s := by
  apply Fits.ext (b.fits_add _ _) (Fits.sup (b.fits_add _ _) (b.fits_add _ _))
  intro i r
  rw [cut_sup', ((b.fits_add x s) r).block_inf_sup ((b.fits_add y s) r)]
  simp only [cut_add, block_inf_glue, cut_sup', (h _).block_inf_sup (k _)]

private def defect (x y z : F L) :=
  size z ^ 2 + size x ^ 2 + size y ^ 2 + 2 * pair x y - 2 * (pair x z + pair y z)

private lemma defect_nonneg (x y z : F L) : 0 ≤ defect x y z := by
  have h : 2 * pair (cadd x y) z ≤ size (cadd x y) ^ 2 + size z ^ 2 := by
    rw [pair]
    linarith only [sq_nonneg (dist (cadd x y) z)]
  rw [size_sq_cadd] at h
  unfold defect
  linarith only [h, pair_cadd x y z]

private lemma defect_cadd (x y : F L) : defect x y (cadd x y) = 0 := by
  rw [defect, size_sq_cadd, AR.pair_comm x (cadd x y), AR.pair_comm y (cadd x y), pair_cadd_left,
    pair_cadd_right]
  ring

private lemma defect_mix (x y z : ι → F L) :
    defect (b.mix x) (b.mix y) (b.mix z) =
      ∑ i, defect (b.piece i (x i)) (b.piece i (y i)) (b.piece i (z i)) := by
  simp only [defect, ← pair_self, b.pair_mix, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Splitting preserves sums whenever both entries and their sum fit.
The metric defect is nonnegative on each block and the total vanishes. -/
lemma Fits.piece_cadd {b : Blocks L ι} {x y} (hx : b.Fits x) (hy : b.Fits y)
    (hz : b.Fits (cadd x y)) (i : ι) :
    b.piece i (cadd x y) = cadd (b.piece i x) (b.piece i y) := by
  have h := b.defect_mix (fun _ => x) (fun _ => y) (fun _ => cadd x y)
  rw [hx.mix_const, hy.mix_const, hz.mix_const, defect_cadd] at h
  apply eq_cadd
  apply sub_nonpos.mp
  exact (Finset.single_le_sum (f := fun j =>
    defect (b.piece j x) (b.piece j y) (b.piece j (cadd x y)))
    (fun _ _ => defect_nonneg ..) (Finset.mem_univ i)).trans_eq h.symm

lemma mix_cadd {x y : ι → F L} (hx : ∀ i, b.Fits (x i)) (hy : ∀ i, b.Fits (y i))
    (hz : ∀ i, b.Fits (cadd (x i) (y i))) :
    b.mix (fun i => cadd (x i) (y i)) = cadd (b.mix x) (b.mix y) := by
  apply eq_cadd
  apply sub_nonpos.mp
  change defect _ _ _ ≤ 0
  rw [defect_mix]
  apply Finset.sum_nonpos
  intro i _
  rw [(hx i).piece_cadd (hy i) (hz i), defect_cadd]

lemma Fits.add_eq_cadd {b : Blocks L ι} {x} (hx : b.Fits x) (s : ι → ℝ) :
    b.add x s = cadd x (b.flag s) := by
  have h := b.mix_cadd (fun _ => hx) (fun i => b.fits_anchor (s i))
    (fun i => by rw [cadd_anchor]; exact hx.shift _)
  simpa only [add, cadd_anchor, hx.mix_const, flag] using h

lemma add_anchor (t : ℝ) (s : ι → ℝ) : b.add (anchor t) s = shift (b.flag s) t := by
  rw [(b.fits_anchor t).add_eq_cadd, anchor_cadd]

lemma simple_mix {x : ι → F L} (hx : ∀ i, Simple (x i)) : Simple (b.mix x) := by
  refine ((Set.Finite.pi' fun i => show (Set.range (cut (x i))).Finite from hx i).image b.glue).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨_,fun i => ⟨t,rfl⟩,(cut_mix ..).symm⟩

lemma simple_flag (s : ι → ℝ) : Simple (b.flag s) :=
  b.simple_mix fun _ => simple_anchor _

lemma simple_add {x} (hx : Simple x) (s) : Simple (b.add x s) :=
  b.simple_mix fun _ => hx.shift _

variable {D : Set L} (hD : IsBasisLattice D) (hb : ∀ i, b.block i ∈ D)
include hD hb

omit hb in
private lemma finite_sup_mem {α : Type} [Finite α] {u : α → L} (h : ∀ i, u i ∈ D) :
    (⨆ i, u i) ∈ D := by
  classical
  letI := Fintype.ofFinite α
  have h' (s : Finset α) : s.sup u ∈ D := by
    induction s using Finset.induction_on with
    | empty => simpa using hD.bot_mem
    | insert i s hi ih => rw [Finset.sup_insert]; exact hD.sup_mem (h i) ih
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using h' Finset.univ

lemma glue_mem {A : ι → L} (h : ∀ i, A i ∈ D) : b.glue A ∈ D :=
  finite_sup_mem hD fun i => hD.inf_mem (hb i) (h i)

lemma mask_mem (s : Set ι) : b.mask s ∈ D :=
  by
    classical
    rw [mask_eq_glue]
    apply b.glue_mem hD hb
    intro i
    split
    · exact hD.top_mem
    · exact hD.bot_mem

lemma grade_mem [LinearOrder ι] {X} (h : X ∈ D) : b.grade X ∈ D :=
  b.glue_mem hD hb fun _ => hD.supClosed (b.mask_mem hD hb _) h

lemma simpleOn_mix {x : ι → F L} (hx : ∀ i, SimpleOn' D (x i)) : SimpleOn' D (b.mix x) := by
  refine ⟨b.simple_mix fun i => (hx i).simple, fun t => ?_⟩
  rw [cut_mix]
  exact b.glue_mem hD hb fun i => (hx i).mem t

lemma simpleOn_add {x} (hx : SimpleOn' D x) (s) : SimpleOn' D (b.add x s) :=
  b.simpleOn_mix hD hb fun _ => hx.shift _

variable [LinearOrder ι]

lemma simpleOn_grF {x} (hx : SimpleOn' D x) : SimpleOn' D (b.grF x) := by
  refine ⟨?_, fun t => by rw [cut_grF]; exact b.grade_mem hD hb (hx.mem t)⟩
  refine ((show (Set.range (cut x)).Finite from hx.simple).image b.grade).subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨_,⟨t,rfl⟩,(cut_grF ..).symm⟩

lemma simpleOn_step (s : ι → ℝ) {T : F L → F L} (hT : ∀ x, SimpleOn' D x → SimpleOn' D (T x))
    {x} (hx : SimpleOn' D x) : SimpleOn' D (b.step s T x) := by
  have hy := b.simpleOn_add hD hb hx s
  refine b.simpleOn_add hD hb (b.simpleOn_grF hD hb ?_) _
  have h := (hy.cadd (hT _ hy) hD.isSublattice).dil (1/2)
  rw [cadd, dil_dil (by norm_num) (by norm_num), show (1:ℝ) / 2 * 2 = 1 by norm_num,
    dil_one_eq] at h
  exact h

omit hD hb
lemma mono_grF : Monotone b.grF := by
  intro x y h
  apply le_iff_cut.mpr
  intro r
  rw [cut_grF, cut_grF]
  exact b.mono_grade (cut_mono' h _)

variable (s : ι → ℝ) (T : F L → F L)
lemma mono_step (h : Monotone T) : Monotone (b.step s T) :=
  fun _ _ le => b.mono_add _ (b.mono_grF (chord_mono (b.mono_add _ le) (h (b.mono_add _ le)) _))

lemma step_anchor (t : ℝ) (h : T (shift (b.flag s) t) = shift (b.flag s) t) :
    b.step s T (anchor t) = anchor t := by
  rw [← add_anchor] at h
  rw [step, h, halfChord_self, (b.fits_add _ _).grF,
    b.add_add, add_neg_cancel, (b.fits_anchor _).add_zero]

lemma cap_step (hm : Monotone T) (h : ∀ t, T (shift (b.flag s) t) = shift (b.flag s) t)
    {x : F L} {a c} (hx : InCap a c x) : InCap a c (b.step s T x) :=
  ⟨(b.step_anchor _ _ _ (h _)).ge.trans (b.mono_step s T hm hx.1),
    (b.mono_step s T hm hx.2).trans (b.step_anchor _ _ _ (h _)).le⟩


end Conjectures.Bsd.ShaAvActivationPrimer.Blocks

open NSA Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.FsRebuildFixed.OpExt Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.ShaOpsSweetspotV2 (opBlockExact)
open Conjectures.Bsd.ShaAccessExact.SceneVExact (warpIso dist_warp warp_shift)
local instance arIdx4 {u : ParamV} (a : ActDataV u) : NSA.HIdx a.S := a.idx

namespace Conjectures.Bsd.ShaAvImpossibleV1.TapeFull
variable {D : Script} {S : SquareFull D} (t : TapeFull S) [t.Register]
    {N : ℕ} (b : Arr D.S (HFin (std N)))

lemma act_sum {ι : Type*} (s : Finset ι) {f : ι → D.R} (h : ∀ i, (f i).Rat D.n) :
    t.act (∑ i ∈ s, f i) = ∑ i ∈ s, t.act (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, t.act_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      t.act_add (h _) (rat_sum s (fun j _ => h j)), ih]

def blockTiles : Tiles t.Reg (Fin N) where
  e i := t.act (opBlockExact b i)
  ortho := by
    constructor
    · intro i
      rw [← t.act_mul (rat_opBlockExact ..) (rat_opBlockExact ..), opBlockExact_idem]
    · intro i j h
      rw [← t.act_mul (rat_opBlockExact ..) (rat_opBlockExact ..),
        opBlockExact_mul, if_neg h, t.act_zero]
  sum_one := by
    rw [← t.act_sum _ (fun i => rat_opBlockExact b i), sum_opBlockExact, t.act_one]

def blocks : Blocks t.Cut (Fin N) := (t.blockTiles b).blocks

lemma blocks_block (i) : (t.blocks b).block i = (t.act (opBlockExact b i)).range := rfl

lemma blocks_split (X) :
    (t.blocks b).Split X ↔ ∀ i, t.Stable (opBlockExact b i) X :=
  (t.blockTiles b).split _

end Conjectures.Bsd.ShaAvImpossibleV1.TapeFull

namespace Conjectures.Bsd.ShaAvArenaV2.Jets.WorkshopV
variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {S : SquareFull D.script} [FlagTheory.{1}] (t : TapeFull S) [t.Register]

lemma offset_eq_flag (N : ℕ) [NeZero N] :
    W.offset t N = (t.blocks (W.label N)).flag (tilt N) := by
  unfold offset
  have h : (fun r => ⨆ i : Fin N, ⨆ _ : r ≤ tilt N i,
        (t.act (opBlockExact (W.label N) i)).range) =
      fun r => cut ((t.blocks (W.label N)).flag (tilt N)) r := by
    funext r
    rw [Blocks.cut_flag]
    rfl
  rw [h]
  exact cut_ext' fun r => congrFun (cut_assemble' (isFil_cut _)) r

lemma cut_offset (N : ℕ) [NeZero N] (r : ℝ) :
    cut (W.offset t N) r = ⨆ i : Fin N, ⨆ _ : r ≤ tilt N i,
      (t.act (opBlockExact (W.label N) i)).range := by
  rw [W.offset_eq_flag, Blocks.cut_flag]
  rfl

end Conjectures.Bsd.ShaAvArenaV2.Jets.WorkshopV

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
variable {u : ParamV} [FlagTheory.{1}]
  {D : ActDataV u} {S : SquareFull D.script}
  (t : TapeFull S) (m : Meter (F t.Cut))
  (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
  {M : Type} (l : LayoutV u M)

instance rowsNe (u : ParamV) : NeZero (rowsV u) := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, rowsV u = 2 ^ l := (upDySpec _).property.1
  exact ⟨by rw [hl]; exact (Nat.two_pow_pos l).ne'⟩

variable [t.Register]

def blocksV := t.blocks (W.label (rowsV u))

def TV (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) := warp (t.act (W.testO J l i β axis))

def stepV (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) :=
  (blocksV t W).step (fullV u) (TV t J W l i β axis)

def movementV (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut) (o : Fin (rowsV u) → ℝ) :=
  let H := (blocksV t W).add z o
  dist (TV t J W l i β axis H) H

structure ComparatorV (Y X : F t.Cut) : Prop where
  close : dist X (clip Y (-C0) C0) ≤ mistV u
  symm : Symmetric t l.y.bits X
  motion (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r) :
    movementV t J W l i β axis X (halfV u) ≤ tolV u

def StepChargeV : Prop :=
  ∀ (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut),
    SimpleOn' {U | t.Small U} z → InCap (-C0) C0 z → (blocksV t W).Fits z →
      let z' := stepV t J W l i β axis z
      let R := (blocksV t W).flag (fullV u)
      spread t.ht z' ≤ spread t.ht z +
        fundV u s * (pair z' R - pair z R + tolV u)


variable (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim)

omit [t.Register] in
lemma isometry_TV : Isometry (TV t J W l i β axis) :=
  Isometry.of_dist_eq fun _ _ => dist_warp ..

lemma Symmetric.fitsV {I} {z : F t.Cut} (h : Symmetric t I z) :
    (blocksV t W).Fits z :=
  fun r => ((t.blocks_split ..)).mpr fun _ =>
    h.pure (good_opBlockExact ..) (cost_opBlockExact ..).le (pure_opBlockExact ..) r

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script}
  {t : TapeFull S} {m : Meter (F t.Cut)} {J : ArchKitV D.arena}
  {s : ℝ} {W : WorkshopV D s} {M : Type} {l : LayoutV u M}
  {Y Y₀ X z : F t.Cut}

section
variable [t.Register]

lemma dist_args_leV (hz : (blocksV t W).Fits z) (hX : (blocksV t W).Fits X) :
    dist ((blocksV t W).add z (fullV u)) ((blocksV t W).add X (halfV u))
      ≤ dist z X + r0 := by
  rw [hz.add_eq_cadd, hX.add_eq_cadd]
  refine (dist_cadd_le ..).trans (add_le_add le_rfl ?_)
  let b := blocksV t W
  have h₁ : (anchor (-r0) : F t.Cut) ≤ b.flag (fullV u) :=
    (b.fits_anchor _).mix_const.ge.trans (b.mono_mix fun i => anchor_mono (Mesh.tilt_large i).le)
  have h₂ : b.flag (fullV u) ≤ b.flag (halfV u) :=
    b.mono_mix fun i => anchor_mono (by
      simp only [halfV,fullV, Pi.smul_apply, smul_eq_mul]
      linarith only [Mesh.tilt_nonpos i])
  have h₃ : b.flag (halfV u) ≤ (anchor 0 : F t.Cut) := by
    refine le_trans ?_ (b.fits_anchor 0).mix_const.le
    refine b.mono_mix fun i => anchor_mono ?_
    simp only [halfV,fullV, Pi.smul_apply, smul_eq_mul]
    linarith only [Mesh.tilt_nonpos i]
  refine (dist_mono_right h₁ h₂).trans ((dist_mono_left
    (h₁.trans h₂) h₃).trans ?_)
  rw [dist_anchor,rate_F', t.total_cut, Real.sqrt_one, one_mul, sub_zero, abs_neg,
    abs_of_nonneg (by norm_num [r0, Mesh.C0] : 0 ≤ r0)]

lemma movement_transferV {N : ℕ} [NeZero N] (hz : (blocksV t W).Fits z)
    (hd : dist (W.offset t N) (W.offset t (rowsV u)) ≤ r0 / N + r0 / rowsV u)
    (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) :
    let H := cadd z (W.offset t N)
    dist (TV t J W l i β axis H) H ≤ movementV t J W l i β axis z (fullV u) +
      2 * (r0 / N + r0 / rowsV u) := by
  intro H
  let H' := (blocksV t W).add z (fullV u)
  let T := TV t J W l i β axis
  have h : dist H H' ≤ r0 / N + r0 / rowsV u := by
    unfold H H'
    rw [hz.add_eq_cadd]
    refine (dist_cadd_le ..).trans ?_
    rw [dist_self, zero_add]
    rw [W.offset_eq_flag t (rowsV u)] at hd
    exact hd
  have e := (dist_triangle (T H) (T H') H).trans
    (add_le_add le_rfl (dist_triangle (T H') H' H))
  have ht : Isometry T := isometry_TV t J W l i β axis
  rw [ht.dist_eq, dist_comm H' H] at e
  change dist (T H) H ≤ dist (T H') H' + _
  linarith only [e, h]

end

variable [v : Fact t.Valid]

lemma Candidate.spread_nonnegV (h : Candidate t m W.port z) (hm : t.Calibrated m) :
    0 ≤ spread t.ht z :=
  spread_nonneg v.out v.out.cheap_top.2 (h.small hm)

lemma descent_movementV (ch : StepChargeV t J W l) (hm : t.Calibrated m)
    (b : ComparatorV t J W l Y X) (c : Clean t m W.port l.mark.bits z)
    (hz : (blocksV t W).Fits z)
    (hmin : ∀ y, Candidate t m W.port y →
      objective t (fundV u s) X z ≤ objective t (fundV u s) X y + tolV u)
    (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r)
    (after : Candidate t m W.port (stepV t J W l i β axis z)) :
    movementV t J W l i β axis z (fullV u) ^ 2 ≤
      4 * (tolV u * (dist z X + r0 + tolV u/2) + 2 * tolV u) := by
  have hX : (blocksV t W).Fits X := Symmetric.fitsV t W b.symm
  have he := (blocksV t W).step_energy (fullV u) (TV t J W l i β axis)
    (isometry_TV t J W l i β axis) hz hX (1/2) (ε := tolV u) (b.motion i β axis hβ)
  have ht : 0 ≤ tolV u := by
    unfold tolV
    generalize 20 * Param.A = n
    exact (inv_P_posV u n).le
  have he' := he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (dist_args_leV hz hX) le_rfl) ht))
  exact movement_sqV after he'
    (ch i β axis z ⟨c.simple, c.toCandidate.small hm⟩ c.cap hz) hmin

lemma descent_of_cleanV (ch : StepChargeV t J W l) (hm : t.Calibrated m)
    (seed : SeedV t m J W l Y)
    (a : StartV t m W Y Y₀) (b : ComparatorV t J W l Y X)
    {N : ℕ} [NeZero N] (hN : u.P ^ (100 * Param.A) ≤ (N : ℝ))
    (clean : ∀ y, Candidate t m W.port y → ∃ z, Clean t m W.port l.mark.bits z ∧
      dist z X = dist y X ∧ spread t.ht z ≤ spread t.ht y)
    (fit : ∀ z, Clean t m W.port l.mark.bits z → (blocksV t W).Fits z)
    (after : ∀ z, Candidate t m W.port z → ∀ i β axis,
      Candidate t m W.port (stepV t J W l i β axis z))
    (offset : dist (W.offset t N) (W.offset t (rowsV u)) ≤ r0 / N + r0 / rowsV u) :
    ∃ z, PreparedV t m J W l N Y z := by
  have hnear : ∃ z, Clean t m W.port l.mark.bits z ∧ ∀ y, Candidate t m W.port y →
      objective t (fundV u s) X z ≤ objective t (fundV u s) X y + tolV u := by
    unfold tolV
    generalize 20 * Param.A = n
    exact a.candidate.near_min_of_clean
      (fun _ hy => Candidate.spread_nonnegV (W := W) hy hm) clean (fund_posV u W.pos)
      (inv_P_posV u n)
  obtain ⟨z,c,hmin⟩ := hnear
  have h₀ := Candidate.spread_nonnegV (W := W) c.toCandidate hm
  obtain ⟨hd,hc,hh⟩ := objective_controlV a b.close h₀ hmin
  refine ⟨z, seed,c.avoids,c.fresh,c.simple,c.cap,hc,hh,?_⟩
  intro i β hβ axis H
  have hmv := descent_movementV ch hm b c (fit _ c) hmin i β axis hβ
    (after _ c.toCandidate i β axis)
  exact (movement_transferV (J := J) (l := l) (fit _ c) offset i β axis).trans
    (transfer_budgetV u hN (movement_budgetV u hd hmv))

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

open NSA Pas
open Conjectures.Bsd.ShaAvJetsComplete.JetsW3
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

lemma round_budgetV (u : ParamV) {s : ℝ} (hs : 0 < s) :
    (C0 + C0) * s ≤ fundV u s * mistV u ^ 2 := by
  have hl := pL_pos_V u
  have he : (C0 + C0) ≤ u.L ^ (7/2 : ℝ) :=
    scale_L_power u (by norm_num) (by norm_num [C0])
  have h : u.L ^ (7/2:ℝ) * (u.L ^ (1/4 : ℝ)) ^ 2 = u.L ^ (4:ℕ) := by
    rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl,
      show (7/2:ℝ) + 1/4 * (↑(2:ℕ):ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
  unfold fundV mistV
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hs.le)
    (sq_nonneg _)).trans_eq (by rw [← h]; ring)

def bevelV (u : ParamV) := (2*C0) / rowsV u

lemma bevel_posV (u : ParamV) : 0 < bevelV u := by
  have hr := Nat.pos_of_ne_zero (NeZero.ne (rowsV u))
  unfold bevelV C0
  positivity

def ribbonV (u : ParamV) := Levels.uniform (rowsV u) (-C0) (bevelV u) (bevel_posV u)

lemma ribbon_loV (u : ParamV) : (ribbonV u).lo = -C0 := by
  change -C0 + ((0:ℕ):ℝ) * bevelV u = -C0
  simp

lemma ribbon_hiV (u : ParamV) : (ribbonV u).hi = C0 := by
  have hr : (rowsV u:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (rowsV u)
  change -C0 + (rowsV u:ℝ) * (2*C0 / rowsV u) = C0
  field_simp
  ring

lemma ribbon_meshV (u : ParamV) : (ribbonV u).mesh ≤ bevelV u := by
  unfold Levels.mesh
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro x (rfl | ⟨i,rfl⟩)
  · exact (bevel_posV u).le
  · change (-C0 + (i.succ.val : ℝ) * bevelV u) -
      (-C0 + (i.castSucc.val : ℝ) * bevelV u) ≤ bevelV u
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    linarith

lemma bevel_le_mistV (u : ParamV) : bevelV u ≤ mistV u := by
  have hl := pL_pos_V u
  have hr := Nat.pos_of_ne_zero (NeZero.ne (rowsV u))
  have h : 2*C0 ≤ u.L ^ (3/4:ℝ) :=
    scale_L_power u (by norm_num) (by norm_num [C0])
  unfold bevelV mistV
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hl (1/4:ℝ)).le).trans ?_
  rw [← Real.rpow_add hl,show (3/4:ℝ) + 1/4 = 1 by norm_num,Real.rpow_one]
  exact (L_le_power_P u (by decide : 1 ≤ 45 * Param.A)).trans (rows_boundsV u).1

namespace Canvas
local instance startPortIdx (u : ParamV) (n : Hy ℕ) (s : ℝ) :
    HIdx (ProdObj (PoolV u n s) (ProbeV u n s)) :=
  hidxProd (hidxPool u n s) (hidxProbe u n s)

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script}
    {t : TapeFull S} [v : Fact t.Valid] {m : Meter (F t.Cut)} {s : ℝ}
    {M : Type} {l : LayoutV u M} {Y : F t.Cut}

lemma start_roundV (hm : t.Calibrated m) (W : WorkshopV D s)
    {B : NSA.Obj.{0}} [HIdx B] {q : HP D.S B} (ho : hpOrth W.port q)
    (hs : SourceV m l q Y s)
    (hB : SmallPort (ProdObj (ProdObj (PoolV u D.n s) (ProbeV u D.n s)) B) D.n) :
    StartV t m W Y ((ribbonV u).round Y) := by
  have h := (ribbonV u).supports_round Y
  refine ⟨⟨h.simple, by simpa only [ribbon_loV,ribbon_hiV] using h.cap,
    ⟨l.y.bits,h.cases_cut .top .bot (fun i => ?_)⟩, ?_⟩, ?_, ?_⟩
  · rw [Levels.cut_round]
    exact hs.recipe _
  · refine ⟨_, hpPair W.port q ho,hB,fun p hp => ⟨?_,h.cases_cut .top .bot (fun i => ?_)⟩⟩
    · simpa only [hpPair_fst_eq] using hpOrth_symm (hpOrth_sub_left (hpOrth_symm hp) hpFst)
    · rw [Levels.cut_round]
      have hq : hpOrth p q := by
        simpa only [hpPair_snd_eq] using hpOrth_symm (hpOrth_sub_left (hpOrth_symm hp) hpSnd)
      exact hs.fresh hm hq _
  · have d := (ribbonV u).dist_round_clip Y
    rw [rate_F',t.total_cut,Real.sqrt_one,one_mul,ribbon_loV,ribbon_hiV] at d
    exact d.trans ((ribbon_meshV u).trans (bevel_le_mistV u))
  · change Conjectures.Bsd.PriceFixed.spread t.ht ((ribbonV u).round Y) ≤ _
    rw [h.spread_eq v.out.cheap_bot.2,v.out.cheap_top.2,mul_zero,zero_add]
    simp_rw [Levels.cut_round]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs.ht hm W.pos.le _)
      ((ribbonV u).jump_pos i).le).trans ?_
    rw [← Finset.sum_mul,Levels.sum_jump,ribbon_loV,ribbon_hiV,sub_neg_eq_add]
    exact round_budgetV u W.pos

end Canvas
end Conjectures.Bsd.ShaAvActivationPrimer.Arch

/- Spectator projections. The changes of representatives use the payload
   argument of M09bOpCore and M12cWorkshop for the same operators. -/
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvJetsComplete
open Filter Classical

private lemma heq_diag_mk {α β R : Type} [Zero R] (e : α = β)
    {d₁ : DecidableEq α} {d₂ : DecidableEq β} (hd : HEq d₁ d₂)
    {f₁ : α → R} {f₂ : β → R} (hf : HEq f₁ f₂) :
    (⟨Matrix α α R, letI := d₁; Matrix.diagonal f₁⟩ : GermKit.D.{0}) =
    ⟨Matrix β β R, letI := d₂; Matrix.diagonal f₂⟩ := by
  subst e; cases eq_of_heq hd; cases eq_of_heq hf; rfl

lemma block_pay {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G]
    {N : ℕ} (u : Fin N) [hS : HIdx S] {j : ShelfModel.Stage} {α : Sample → Type}
    {dv : ∀ k, DecidableEq (α k)} {fv : ∀ k, α k → Fin N} {fn : Arr S (HFin (std N))}
    (hSt : S.token = g j α) (hD : payload hS.idxDec = pay j dv)
    (hf : payload fn = pay j fv) :
    payload (opBlockExact (K := K) (G := G) fn u) =
      pay j (fun k => letI := dv k;
        Matrix.diagonal (fun i : α k => if fv k i = u then (1 : MonoidAlgebra K G) else 0)) := by
  unfold opBlockExact
  rw [Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload]
  let s0 := (obj_single_tok S).choose
  let α0 := (obj_single_tok S).choose_spec.choose
  have hS0 : S.token = g s0 α0 := (obj_single_tok S).choose_spec.choose_spec
  have hD0 : (DecEqObj S).token = g s0 (fun k => DecidableEq (α0 k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS0]; rfl
  have hfin : (HFin (std N)).token = g s0 (fun _ => Fin N) := by
    rw [HFin,NSA.Obj.token_ofToken]; exact Subtype.ext rfl
  have hF0 : (Arr S (HFin (std N))).token = g s0 (fun k => α0 k → Fin N) := by
    rw [Arr, obj₂, NSA.Obj.token_ofToken, hS0,hfin]; rfl
  let pd := exists_pay ((tok_payload hS.idxDec).trans hD0)
  let rd := pd.choose
  let d0 := pd.choose_spec.choose
  have hd0 : pay rd.stage d0 = payload hS.idxDec := pd.choose_spec.choose_spec
  let pf := exists_pay ((tok_payload fn).trans (hF0.trans (g_reidx rd _).symm))
  let rf := pf.choose
  let f0 := pf.choose_spec.choose
  have hf0 : pay rf.stage f0 = payload fn := pf.choose_spec.choose_spec
  change pay rf.stage (fun k => letI := d0 (rf k);
    Matrix.diagonal (fun i : α0 (rd (rf k)) => if f0 k i = u then (1 : MonoidAlgebra K G) else 0)) = _
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left rf.stage j)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right rf.stage j)
  rw [← pay_reidx r1, ← pay_reidx r2]
  have hSeq : g rf.stage (fun k => α0 (rd (rf k))) = g j α :=
    (g_reidx (rd.comp rf) α0).trans (hS0.symm.trans hSt)
  have hDeq : pay rf.stage (fun k => d0 (rf k)) = pay j dv :=
    (pay_reidx rf d0).trans (hd0.trans hD)
  exact geq.mpr (((g_type_eq hSeq).and ((pay_heq_of_eq hDeq).and (pay_heq_of_eq (hf0.trans hf)))).mono
    fun k ⟨he, ⟨_, hhd⟩, ⟨_, hhf⟩⟩ =>
      heq_diag_mk he hhd (by
        have he' : α0 (rd (rf (r1 k))) = α (r2 k) := he
        have : ∀ {γ δ : Type} (e : γ = δ) {f₁ : γ → Fin N} {f₂ : δ → Fin N}, HEq f₁ f₂ →
            HEq (fun i : γ => if f₁ i = u then (1 : MonoidAlgebra K G) else 0)
                (fun i : δ => if f₂ i = u then (1 : MonoidAlgebra K G) else 0) := by
          intro γ δ e f₁ f₂ hf'; subst e; cases eq_of_heq hf'; rfl
        exact this he' hhf))


private lemma d_eq_heq_m {α β : Type} {a : α} {b : β}
    (h : (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩) : α = β ∧ HEq a b := by
  cases h; exact ⟨rfl, HEq.rfl⟩

private lemma d_mk_eq_m {α β : Type} {a : α} {b : β} (e : α = β) (h : HEq a b) :
    (⟨α, a⟩ : NSA.GermKit.D.{0}) = ⟨β, b⟩ := by
  subst e; cases eq_of_heq h; rfl

private lemma same_stage_heq_m {j : ShelfModel.Stage} {α₁ α₂ : Sample → Type}
    {v₁ : ∀ k, α₁ k} {v₂ : ∀ k, α₂ k} (h : pay j v₁ = pay j v₂) :
    ∀ᶠ k in base j, α₁ k = α₂ k ∧ HEq (v₁ k) (v₂ k) :=
  (geq.mp h).mono fun _ hk => d_eq_heq_m hk


lemma get_pay {S A : NSA.Obj.{0}} {x : HP S A}
    {s : ShelfModel.Stage} {α β : Sample → Type}
    (hS : S.token = GermKit.g s α) (hA : A.token = GermKit.g s β)
    {xv : ∀ k, Port (α k) (β k)}
    (hx : payload x = pay s xv) :
    payload (hpGet x) = pay s (fun k => (xv k).get) := by
  let pt := obj_pair_tok S A
  let s0 := pt.choose; let α0 := pt.choose_spec.choose; let β0 := pt.choose_spec.choose_spec.choose
  have hS0 : S.token = GermKit.g s0 α0 := pt.choose_spec.choose_spec.choose_spec.1
  have hA0 : A.token = GermKit.g s0 β0 := pt.choose_spec.choose_spec.choose_spec.2
  have hP0 : (HP S A).token = GermKit.g s0 (fun k => Port (α0 k) (β0 k)) := by
    rw [HP, obj₂, NSA.Obj.token_ofToken, hS0, hA0]; rfl
  let px := exists_pay ((tok_payload x).trans hP0)
  let rx := px.choose; let x0 := px.choose_spec.choose
  have hget : payload (hpGet x) = pay rx.stage (fun k => (x0 k).get) := by
    unfold hpGet; dsimp only; exact Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload _ _
  have hS1 : S.token = GermKit.g rx.stage (fun k => α0 (rx k)) :=
    hS0.trans (g_reidx rx α0).symm
  have hA1 : A.token = GermKit.g rx.stage (fun k => β0 (rx k)) :=
    hA0.trans (g_reidx rx β0).symm
  have hget_s : payload (hpGet x) = pay s (fun k => (xv k).get) := by
    let w := rx.stage.joint s
    let q0 := Reidx.grow (ShelfModel.Stage.le_joint_left rx.stage s)
    let q1 := Reidx.grow (ShelfModel.Stage.le_joint_right rx.stage s)
    rw [hget, ← pay_reidx q0, ← pay_reidx q1]
    have eS : ∀ᶠ k in base w, α0 (rx (q0 k)) = α (q1 k) :=
      geq.mp ((g_reidx q0 _).trans (hS1.symm.trans (hS.trans (g_reidx q1 α).symm)))
    have eA : ∀ᶠ k in base w, β0 (rx (q0 k)) = β (q1 k) :=
      geq.mp ((g_reidx q0 _).trans (hA1.symm.trans (hA.trans (g_reidx q1 β).symm)))
    have ex : ∀ᶠ k in base w, HEq (x0 (q0 k)) (xv (q1 k)) :=
      (same_stage_heq_m ((pay_reidx q0 _).trans
        (px.choose_spec.choose_spec.trans (hx.trans (pay_reidx q1 xv).symm)))).mono fun _ h => h.2
    refine geq.mpr ((eS.and (eA.and ex)).mono fun k ⟨es, ea, hx'⟩ => ?_)
    have : ∀ {X₁ X₂ Y₁ Y₂ : Type} (e1 : X₁ = X₂) (e2 : Y₁ = Y₂)
        {p₁ : Port X₁ Y₁} {p₂ : Port X₂ Y₂}, HEq p₁ p₂ →
        (⟨X₁ → Y₁, p₁.get⟩ : NSA.GermKit.D.{0}) = ⟨X₂ → Y₂, p₂.get⟩ := by
      intro X₁ X₂ Y₁ Y₂ e1 e2 p₁ p₂ hp'; subst e1; subst e2; cases eq_of_heq hp'; rfl
    exact this es ea hx'
  exact hget_s


private lemma comp_value {a b c a' b' c' : Type} {X Y : GermKit.D.{0}}
    {f : b' → c'} {g : a' → b'} (ea : a = a') (eb : b = b') (ec : c = c')
    (ef : X = ⟨b' → c',f⟩) (eg : Y = ⟨a' → b',g⟩) :
    (if h : X.type = (b → c) ∧ Y.type = (a → b) then
      (⟨a → c,fun x => (cast h.1 X.val) ((cast h.2 Y.val) x)⟩ : GermKit.D.{0})
    else ⟨Unit,()⟩) = ⟨a' → c',fun x => f (g x)⟩ := by
  subst a; subst b; subst c; subst X; subst Y
  rw [dif_pos ⟨rfl,rfl⟩]
  rfl

lemma comp_pay {A B C : NSA.Obj.{0}} {f : Arr B C} {g : Arr A B}
    {j : ShelfModel.Stage} {a b c : Sample → Type}
    {F : ∀ k, b k → c k} {G : ∀ k, a k → b k}
    (ha : A.token = GermKit.g j a) (hb : B.token = GermKit.g j b)
    (hc : C.token = GermKit.g j c) (hF : payload f = pay j F) (hG : payload g = pay j G) :
    payload (Buckets.arrComp f g) = pay j (fun k x => F k (G k x)) := by
  classical
  let s := (support A.token).joint ((support B.token).joint ((support C.token).joint
    ((support (payload f)).joint (support (payload g)))))
  let α := (support_le (d := A.token) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose
  have hA : GermKit.g s α = A.token :=
    (support_le (d := A.token) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose_spec
  let β := (support_le (d := B.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose
  have hB : GermKit.g s β = B.token :=
    (support_le (d := B.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose_spec
  let γ := (support_le (d := C.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))).choose
  have hC : GermKit.g s γ = C.token :=
    (support_le (d := C.token) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..)))).choose_spec
  let fv := (support_le (d := payload f) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose
  have hf : GermKit.g s fv = payload f :=
    (support_le (d := payload f) (j := s) ((ShelfModel.Stage.le_joint_left ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose_spec
  let gv := (support_le (d := payload g) (j := s) ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose
  have hg : GermKit.g s gv = payload g :=
    (support_le (d := payload g) (j := s) ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))))).choose_spec
  let d := GermKit.g s (fun m =>
    if h : (fv m).type = (β m → γ m) ∧ (gv m).type = (α m → β m) then
      (⟨α m → γ m, fun a => (cast h.1 (fv m).val) ((cast h.2 (gv m).val) a)⟩ : GermKit.D.{0})
    else ⟨Unit, ()⟩)

  unfold Buckets.arrComp
  rw [Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload]
  change d = _
  unfold d
  let r := Reidx.grow (ShelfModel.Stage.le_joint_left s j)
  let q := Reidx.grow (ShelfModel.Stage.le_joint_right s j)
  rw [← g_reidx r, ← pay_reidx q]
  have ef := geq.mp ((g_reidx r fv).trans ((hf.trans hF).trans (pay_reidx q F).symm))
  have eg := geq.mp ((g_reidx r gv).trans ((hg.trans hG).trans (pay_reidx q G).symm))
  refine geq.mpr (((g_type_eq (hA.trans ha)).and ((g_type_eq (hB.trans hb)).and
    ((g_type_eq (hC.trans hc)).and (ef.and eg)))).mono ?_)
  rintro k ⟨ea,eb,ec,ef',eg'⟩
  exact comp_value ea eb ec ef' eg'

lemma hFin_token (N : ℕ) (j : ShelfModel.Stage) :
    (HFin (std N)).token = GermKit.g j (fun _ => Fin N) := by
  rw [HFin,NSA.Obj.token_ofToken]
  exact Subtype.ext rfl

lemma block_inflate {S A : NSA.Obj.{0}} [HIdx S] [HIdx A] {K : Type} [Field K]
    {N : ℕ} (p : HP S A) (fn : Arr A (HFin (std N))) (u : Fin N) :
    Op.inflate p (opBlockExact (K := K) (G := Gate) fn u) =
      opBlockExact (Buckets.arrComp fn (hpGet p)) u := by
  obtain ⟨j,α,β,fS,dS,fA,dA,pv,_,hSt,hAt,hfS,hdS,hfA,hdA,hP,_⟩ :=
    OpAlg.inflate_repr p (0 : Op A K Gate)
  have hF0 : (Arr A (HFin (std N))).token = GermKit.g j (fun k => β k → Fin N) := by
    rw [Arr,obj₂,NSA.Obj.token_ofToken,hAt,hFin_token N j]; rfl
  obtain ⟨rf,fv,hfv⟩ := exists_pay ((tok_payload fn).trans hF0)
  have hSr := hSt.trans (g_reidx rf α).symm
  have hAr := hAt.trans (g_reidx rf β).symm
  have hPr := hP.trans (pay_reidx rf pv).symm
  have hfn := comp_pay hSr hAr (hFin_token N rf.stage) hfv.symm (get_pay hSr hAr hPr)
  have ha := block_pay (K := K) (G := Gate) u hAr (hdA.trans (pay_reidx rf dA).symm) hfv.symm
  have hb := block_pay (K := K) (G := Gate) u hSr (hdS.trans (pay_reidx rf dS).symm) hfn
  refine OpAlg.op_eq_of_pay (Conjectures.Bsd.ShaAvJetsComplete.OpExt.inflate_pay hSr hAr hPr ha) hb ?_
  refine Eventually.of_forall fun k => ?_
  letI : DecidableEq (β (rf k)) := dA (rf k)
  letI : DecidableEq (α (rf k)) := dS (rf k)
  refine Matrix.ext fun s t => ?_
  change (pv (rf k)).infM (Matrix.diagonal fun i => if fv k i = u then
      (1 : MonoidAlgebra K Gate) else 0) s t =
    Matrix.diagonal (fun i => if fv k ((pv (rf k)).get i) = u then
      (1 : MonoidAlgebra K Gate) else 0) s t
  rw [Port.infM, Port.vary, Matrix.of_apply]
  by_cases hst : s = t
  · subst hst
    have hf : (pv (rf k)).Fiber s s := (pv (rf k)).put_get s
    rw [if_pos hf, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hst]
    by_cases hf : (pv (rf k)).Fiber s t
    · have hne : (pv (rf k)).get s ≠ (pv (rf k)).get t := fun he =>
        hst (by rw [← hf, ← he, (pv (rf k)).put_get])
      rw [if_pos hf, Matrix.diagonal_apply_ne _ hne]
    · rw [if_neg hf]


end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script}
  {t : TapeFull S} [t.Register] {m : Meter (F t.Cut)} {s : ℝ} {W : WorkshopV D s}
  {z : F t.Cut}

local instance projIdx (u : ParamV) (n : Hy ℕ) (s : ℝ) : HIdx (ProbeV u n s) :=
  hidxProbe u n s

local instance projPortIdx (u : ParamV) (n : Hy ℕ) (s : ℝ) :
    HIdx (ProdObj (PoolV u n s) (ProbeV u n s)) :=
  hidxProd (hidxPool u n s) (hidxProbe u n s)

lemma block_portV (W : WorkshopV D s) {N : ℕ} [NeZero N] (i : Fin N) :
    OnPort W.probe (opBlockExact (K := D.K) (W.label N) i) :=
  ⟨_,Projection.block_inflate W.probe (Buckets.bucket N _) i⟩

lemma Clean.fitsV {T₀} (h : Clean t m W.port T₀ z) : (blocksV t W).Fits z := by
  intro r
  refine (t.blocks_split ..).mpr fun i => ?_
  exact ((h.fresh r).sub hpSnd) (rat_opBlockExact ..) (pure_opBlockExact ..) (block_portV W i)


open Conjectures.Bsd.ShaAccessExact.SceneVExact (cut_warp_of_bijective)

variable {M : Type} {l : LayoutV u M} {J : ArchKitV D.arena}
    {i : Fin (pCap u)} {β : M → ℤ} {axis : Fin u.dim}

lemma basis_recipeV (I : Set ℕ) : IsBasisLattice {U | t.Recipe m I U} where
  top_mem := .top
  bot_mem := .bot
  infClosed _ _ h k := TapeFull.Recipe.inf h k
  supClosed _ _ h k := TapeFull.Recipe.sup h k

lemma simpleOn_stepV (ha : t.Auto l.bits (W.testO J l i β axis))
    (U : Set t.Cut) (base : IsBasisLattice U)
    (hb : ∀ k, (blocksV t W).block k ∈ U)
    (hT : Set.MapsTo (t.act (W.testO J l i β axis)).map U U)
    (hz : SimpleOn' U z) : SimpleOn' U (stepV t J W l i β axis z) := by
  refine Blocks.simpleOn_step _ base hb _ (fun x h => ?_) hz
  refine ⟨simple_warpV _ h.simple,fun r => ?_⟩
  rw [TV,cut_warp_of_bijective _ _ ha.bij]
  exact hT (h.mem r)

lemma Candidate.after_stepV (h : Candidate t m W.port z)
    (ha : t.Auto l.bits (W.testO J l i β axis))
    (fix : TV t J W l i β axis ((blocksV t W).flag (fullV u)) =
      (blocksV t W).flag (fullV u)) :
    Candidate t m W.port (stepV t J W l i β axis z) := by
  obtain ⟨I,hI⟩ := h.recipe
  let I' := I ∪ l.bits
  have recp : SimpleOn' {U | t.Recipe m I' U} (stepV t J W l i β axis z) := by
    refine simpleOn_stepV ha _ (basis_recipeV _)
      (fun _ => TapeFull.Recipe.proj (good_opBlockExact ..) (pure_opBlockExact ..) (opBlockExact_idem ..))
      (fun _ hx => TapeFull.Recipe.map (ha.mono ?_) hx)
      ⟨h.simple, fun r => (hI r).mono ?_⟩
    · exact Finset.coe_subset.mpr Finset.subset_union_right
    · exact Finset.coe_subset.mpr Finset.subset_union_left
  refine ⟨recp.simple,?_,⟨I',recp.mem⟩,?_⟩
  · refine Blocks.cap_step _ _ _ (warp_monoV _) ?_ h.cap
    intro c
    exact (warp_shift ..).trans (congrArg (shift · c) fix)
  obtain ⟨B,p,hB,hu⟩ := h.spare
  refine ⟨B,p,hB,fun q hq => ?_⟩
  obtain ⟨hqp,hf⟩ := hu q hq
  have hpool : hpOrth q W.pool := hpOrth_symm (hpOrth_sub_left (hpOrth_symm hqp) hpFst)
  have hprobe : hpOrth q W.probe := hpOrth_symm (hpOrth_sub_left (hpOrth_symm hqp) hpSnd)
  have hst : hpOrth q (W.station (some i)) :=
    hpOrth_symm (hpOrth_sub_left (hpOrth_symm hpool) _)
  have hb : hpOrth q (W.both (some i)) := hpOrth_pair hst hprobe _
  letI := hidxBoth u D.n s (some i)
  have ho : OnPort (W.both (some i)) (W.testO J l i β axis) := ⟨_,rfl⟩
  refine ⟨hqp,(simpleOn_stepV ha _ (t.basis_fresh q) ?_
    (fun _ hx => TapeFull.Fresh.map hx ha.rat ho hb) ⟨h.simple,hf⟩).mem⟩
  intro k
  unfold blocksV
  rw [t.blocks_block, ← Stage.Obj.Hom.map_top]
  exact TapeFull.Fresh.top.map (rat_opBlockExact ..) (block_portV W k)
    (hpOrth_symm (hpOrth_sub_left (hpOrth_symm hqp) hpSnd))

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvJetsComplete
open Filter Classical

private lemma diagonal_separated {k m n : ℕ} [NeZero m] [NeZero n] {R : Type} [Semiring R]
    (hf : Fintype (Fin k)) (hd : DecidableEq (Fin k)) (i : Fin m) (j : Fin n)
    (h : tilt n j + r0/m < tilt m i) :
    letI := hf
    letI := hd
    (Matrix.diagonal (fun x => if Buckets.bucketStd n k x = j then (1 : R) else 0)) *
      Matrix.diagonal (fun x => if Buckets.bucketStd m k x = i then (1 : R) else 0) = 0 := by
  letI := hf
  letI := hd
  apply Matrix.ext
  intro x y
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hx : x = z
  · subst z
    by_cases hy : x = y
    · subst y
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
      split_ifs with h₁ h₂
      · have hn := (Mesh.bucketStd_tilt_bounds n x).1
        have hm := (Mesh.bucketStd_tilt_bounds m x).2
        rw [h₁] at hn
        rw [h₂] at hm
        linarith only [h,hn,hm]
      all_goals simp
    · rw [Matrix.diagonal_apply_ne _ hy,mul_zero]
  · rw [Matrix.diagonal_apply_ne _ hx,zero_mul]

lemma bucket_separated {m n : ℕ} [NeZero m] [NeZero n] (k : Hy ℕ) [idx : HIdx (HFin k)]
    {K : Type} [Field K] (i : Fin m) (j : Fin n) (h : tilt n j + r0/m < tilt m i) :
    opBlockExact (K := K) (G := Gate) (Buckets.bucket n k) j *
    opBlockExact (Buckets.bucket m k) i = 0 := by
  let s := support (germEquiv ℕ k)
  let kv := (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose
  have hk : GermKit.g s kv = germEquiv ℕ k :=
    (support_le (d := germEquiv ℕ k) (j := s) le_rfl).choose_spec
  have hS : (HFin k).token = GermKit.g s (fun t => Fin (kv t)) := by
    rw [HFin, NSA.Obj.token_ofToken, ← hk]; rfl
  have hF : (FintObj (HFin k)).token = GermKit.g s (fun t => Fintype (Fin (kv t))) := by
    rw [FintObj,obj₁,NSA.Obj.token_ofToken,hS]; rfl
  have hD : (DecEqObj (HFin k)).token = GermKit.g s (fun t => DecidableEq (Fin (kv t))) := by
    rw [DecEqObj,obj₁,NSA.Obj.token_ofToken,hS]; rfl
  obtain ⟨r,fv,hf⟩ := exists_pay ((tok_payload idx.idxFin).trans hF)
  obtain ⟨q,dv,hd⟩ := exists_pay ((tok_payload idx.idxDec).trans
    (hD.trans (g_reidx r _).symm))
  let a := r.comp q
  have hS' := hS.trans (g_reidx a _).symm
  have buck (N : ℕ) [NeZero N] :
      payload (Buckets.bucket N k) = pay a.stage (fun t => Buckets.bucketStd N (kv (a t))) := by
    rw [pay_reidx a (fun t => Buckets.bucketStd N (kv t))]
    unfold Buckets.bucket
    exact Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload _ _
  have hm := block_pay (K := K) (G := Gate) i hS' hd.symm (buck m)
  have hn := block_pay (K := K) (G := Gate) j hS' hd.symm (buck n)
  refine OpAlg.op_eq_of_pay
    (Conjectures.Bsd.ShaAvJetsComplete.OpExt.mul_pay hS' (hf.symm.trans (pay_reidx q fv).symm)
      hd.symm hn hm)
    (Conjectures.Bsd.ShaAvJetsComplete.OpExt.zero_pay hS') ?_
  exact Eventually.of_forall fun w => diagonal_separated (fv (q w)) (dv w) i j h

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Conjectures.Bsd.ShaAvJetsComplete
open Stage.Obj

variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {S : SquareFull D.script} [FlagTheory.{1}] (t : TapeFull S) [t.Register]

lemma offset_separatedV {m n : ℕ} [NeZero m] [NeZero n] (i : Fin m) (j : Fin n)
    (h : tilt n j + r0/m < tilt m i) :
    opBlockExact (K := D.K) (G := Gate) (W.label n) j * opBlockExact (W.label m) i = 0 := by
  letI : HIdx (HFin (pK u D.n s)) := hidxProbe u D.n s
  unfold WorkshopV.label
  rw [← Projection.block_inflate,← Projection.block_inflate,← OpAlg.inflate_mul,
    Projection.bucket_separated _ i j h,OpAlg.inflate_zero]

lemma offset_shiftV (m n : ℕ) [NeZero m] [NeZero n] {c : ℝ} (hc : r0 / m ≤ c) :
    W.offset t m ≤ shift (W.offset t n) c := by
  refine le_iff_cut.mpr fun r => ?_
  rw [cut_shift,W.cut_offset,W.cut_offset]
  refine iSup₂_le fun i hi => ?_
  let U := (t.act (opBlockExact (W.label m) i)).range
  have e : (∑ j : Fin n, t.act (opBlockExact (W.label n) j)) = 1 :=
    (t.blockTiles (W.label n)).sum_one
  change U ≤ _
  nth_rw 1 [← Hom.one_map U, ← e]
  refine Hom.sum_map_le fun j _ => ?_
  by_cases hj : r - c ≤ tilt n j
  · refine le_iSup₂_of_le j hj ?_
    exact ((t.act _).map_mono le_top).trans_eq (Hom.map_top _)
  · have hz : tilt n j + r0 / m < tilt m i := by linarith only [hi,hj,hc]
    unfold U
    rw [← Hom.map_top,← Hom.mul_map,← t.act_mul (rat_opBlockExact ..) (rat_opBlockExact ..),
      offset_separatedV W i j hz,t.act_zero,Hom.zero_map]
    exact bot_le

lemma dist_offsetV (m n : ℕ) [NeZero m] [NeZero n] :
    dist (W.offset t m) (W.offset t n) ≤ r0 / m + r0 / n := by
  have hm : 0 ≤ r0 / m := by unfold r0 Mesh.C0; positivity
  have hn : 0 ≤ r0 / n := by unfold r0 Mesh.C0; positivity
  have h := add_nonneg hm hn
  rw [← AR.dist_inf_sup]
  refine (dist_mono_left (inf_le_left.trans le_sup_left)
    (z := shift (W.offset t m ⊓ W.offset t n) (r0 / m + r0 / n)) ?_).trans_eq ?_
  · rw [shift_inf,sup_le_iff,le_inf_iff,le_inf_iff]
    exact ⟨⟨le_shift _ h,offset_shiftV W t m n (le_add_of_nonneg_right hn)⟩,
      offset_shiftV W t n m (le_add_of_nonneg_left hm),le_shift _ h⟩
  · rw [dist_comm,dist_to_shift,abs_of_nonneg h,rate_F',t.total_cut,Real.sqrt_one,one_mul]

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Photon
open Conjectures.Bsd.ShaAvJetsComplete hiding pair

lemma foil_near_budgetV (u : ParamV) : 5 * seedErrV u ≤ mistV u := by
  have hl := pL_pos_V u
  have h : 5 ≤ u.L ^ (1/12 : ℝ) :=
    scale_L_power _ (by norm_num) (by norm_num)
  rw [seedErrV,mistV,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hl _).le).trans_eq ?_
  rw [← Real.rpow_add hl]
  norm_num

lemma foil_bevelV (u : ParamV) : bevelV u ≤ 1 / u.L ^ 2 := by
  have hl := pL_pos_V u
  have hr := NeZero.pos (rowsV u)
  have h : 2 * C0 ≤ u.L := by
    simpa only [Real.rpow_one] using
      scale_L_power u (ε := 1) (c := 2*C0) (by norm_num) (by norm_num [C0])
  rw [bevelV,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
  rw [← pow_succ']
  exact (pow_le_pow_left₀ hl.le (L_le_power_P u (by decide : 1 ≤ 1) |>.trans_eq (pow_one _))
    3).trans ((pow_le_pow_right₀ (ShaAvActivationPrimer.one_le_P u)
      (by decide : 3 ≤ 45 * Param.A)).trans (rows_boundsV u).1)

lemma foil_distance_budgetV (u : ParamV) :
    Real.sqrt ((C0 - -C0)*((C0 - -C0)*((rowsV u:ℝ) / cellsV u + bevelV u))) ≤ seedErrV u := by
  have hl := pL_pos_V u
  have h1 : 1 ≤ u.L := by
    simpa only [Real.rpow_one] using
      scale_L_power u (ε := 1) (c := 1) (by norm_num) (by norm_num)
  have hz : (rowsV u:ℝ) / cellsV u + bevelV u ≤ 2 / u.L ^ 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    refine add_le_add ((rows_fluxV u).trans ?_) (foil_bevelV u)
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ h1 (by decide : 2 ≤ 30))
  let K := C0 - -C0
  have hk : 0 ≤ K := by norm_num [K,C0]
  have h : K * (K * 2) ≤ u.L ^ (4/3:ℝ) := scale_L_power _ (by norm_num) (by norm_num [K,C0])
  rw [Real.sqrt_le_iff,seedErrV,div_pow,one_pow]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hk) hk).trans ?_⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl,
    show (4/3:ℝ) + 1/3 * (↑(2:ℕ):ℝ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast]

variable (u : ParamV)
lemma ribbon_valV (i : Fin (ribbonV u).n) :
    (ribbonV u).val i.succ = C0 - i.rev.val * bevelV u := by
  nth_rw 1 [← ribbon_hiV u]
  change -C0 + i.succ.val * bevelV u = -C0 + rowsV u * bevelV u - _
  have hi : i.rev.val + i.succ.val = rowsV u := by
    change _ = (ribbonV u).n
    rw [Fin.val_rev, Fin.val_succ]
    omega
  rw [show (rowsV u : ℝ) = i.rev.val + (i.succ.val : ℝ) by exact_mod_cast hi.symm]
  ring

namespace Canvas

variable {u} [FlagTheory.{1}]
    {D : ActDataV u} {S : SquareFull D.script}
    {t : TapeFull S} [Fact t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) {M : Type}

def stripCutV (m : Meter (F t.Cut)) (l : LayoutV u M) (i : Fin (ribbonV u).n) :=
  c.taper (rowsV u) i.rev.val (cut (c.photoV m l) ((ribbonV u).val i.succ))

def foilV (m : Meter (F t.Cut)) (l : LayoutV u M) : F t.Cut :=
  (ribbonV u).flag (c.stripCutV m l)

variable (l : LayoutV u M)

lemma ribbon_supportsV : (ribbonV u).Supports' (c.foilV m l) :=
  (ribbonV u).supports_flag _

lemma cap_foilV : InCap (-C0) C0 (c.foilV m l) := by
  simpa only [ribbon_loV,ribbon_hiV] using (c.ribbon_supportsV l (m := m)).cap

include hm

lemma stripCut_antiV : Antitone (c.stripCutV m l) := by
  intro i j hij
  refine c.taper_mono (antitone_cut' _ ((ribbonV u).strictMono.monotone
    (Fin.succ_le_succ_iff.mpr hij))) (by rw [Fin.val_rev,Fin.val_rev]; omega) ?_
  exact c.back_imageV hm (orbit_centerV l) _ _

lemma cut_foilV (i) :
    cut (c.foilV m l) ((ribbonV u).val i.succ) = c.stripCutV m l i :=
  (ribbonV u).cut_flag (c.stripCut_antiV hm l) i

lemma stable_foilV {f : D.script.R} (hf : f.Good D.n) (hz : f.cost D.n ≤ 0)
    (h : ∀ r, t.Stable f (cut (c.photoV m l) r)) :
    ∀ r, t.Stable f (cut (c.foilV m l) r) := by
  refine (c.ribbon_supportsV l).cases_cut (show t.Stable f ⊤ from le_top) (show t.Stable f ⊥ from (Stage.Obj.Hom.map_bot _).le) ?_
  intro i
  rw [c.cut_foilV hm]
  exact c.stable_taper hf hz (i.rev.isLt.le.trans (rows_leV u)) (h _)

lemma symmetric_foilV : Symmetric t l.y.bits (c.foilV m l) where
  gate _ hg := c.stable_foilV hm l (OpAlg.good_gate _) (OpAlg.cost_gate ..).le
    (c.gate_imageV hm (orbit_centerV l) (center_depV ..) hg)
  pure _ hf hz hp := c.stable_foilV hm l hf hz (c.pure_imageV hm (orbit_centerV l) hf hp hz)

lemma taper_cutV {r : ℝ} (h : -C0 < r) (h' : r ≤ C0) :
    ∃ (a : ℝ) (p : ℕ), cut (c.foilV m l) r =
        c.taper (rowsV u) p (cut (c.photoV m l) a) ∧
      p ≤ rowsV u ∧ a = C0 - p * bevelV u ∧ r ≤ a ∧ a ≤ r + bevelV u := by
  obtain ⟨i,hil,hir⟩ : ∃ i : Fin (ribbonV u).n, (ribbonV u).val i.castSucc < r ∧
      r ≤ (ribbonV u).val i.succ := by
    cases r using (ribbonV u).cases with
    | lo e => rw [ribbon_loV] at e; exact (not_le.mpr h e).elim
    | hi e => rw [ribbon_hiV] at e; exact (not_lt.mpr h' e).elim
    | gap i e f => exact ⟨i,e,f⟩
  rw [(c.ribbon_supportsV l).gap i hil hir,c.cut_foilV hm]
  refine ⟨_,_,rfl,i.rev.isLt.le,ribbon_valV u i,hir,?_⟩
  linarith only [hil,(show _ - _ ≤ _ from ((ribbonV u).jump_le i).trans (ribbon_meshV u))]

lemma dist_foilV : dist (c.foilV m l) (clip (c.photoV m l) (-C0) C0) ≤ seedErrV u := by
  have hl : -C0 ≤ C0 := by norm_num [C0]
  refine (dist_of_cuts hl (c.cap_foilV l) (inCap_clip _ hl)
    (ε := rowsV u / (cellsV u : ℝ) + bevelV u) ?_).trans ?_
  · intro r hr
    obtain ⟨a,p,e,hp,-,ha,h'⟩ := c.taper_cutV hm l hr.1 hr.2
    rw [e,CutTheory.cut_clip,if_neg hr.1.not_ge, if_pos hr.2]
    refine (dist_triangle _ (cut (c.photoV m l) a) _).trans (add_le_add
      (c.dist_taper (rows_leV u) hp (c.back_imageV hm (orbit_centerV l) ..)) ?_)
    rw [dist_comm]
    exact (gaussian_cut_lip (v := 2) (by norm_num) (c.law_imageV hm (orbit_centerV l))
      ha).trans (by linarith only [h'])
  · exact foil_distance_budgetV u


lemma comparator_foilV (J : ArchKitV D.arena) (W : WorkshopV D s)
    {Y} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u)
    (move : ∀ (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim), (∀ x, |β x| ≤ u.r) →
      movementV t J W l i β axis (c.foilV m l) (halfV u) ≤ tolV u) :
    ComparatorV t J W l Y (c.foilV m l) where
  symm := c.symmetric_foilV hm l
  motion := move
  close := (dist_triangle ..).trans ((add_le_add (c.dist_foilV hm l)
    ((dist_clip_le ..).trans hy)).trans (by linarith only [foil_near_budgetV u]))


theorem prepare_of_flowV (J : ArchKitV D.arena) (W : WorkshopV D s)
    {N : ℕ} [NeZero N] (hN : u.P ^ (100 * Param.A) ≤ (N : ℝ))
    (orth : ∀ {I J : Finset ℕ} {x y}, Disjoint I J → m.Ch I x → m.Ch J y →
      pair x (clip y (-C0) C0) = 0)
    (ch : StepChargeV t J W l)
    (move : ∀ (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim), (∀ x, |β x| ≤ u.r) →
      movementV t J W l i β axis (c.foilV m l) (halfV u) ≤ tolV u)
    (test : ∀ i β axis, t.Auto l.bits (W.testO J l i β axis) ∧
      TV t J W l i β axis ((blocksV t W).flag (fullV u)) = (blocksV t W).flag (fullV u)) :
    ∃ Y Z, PreparedV t m J W l N Y Z := by
  obtain ⟨q,ho,hB⟩ := Spectator.seed_portV D W
  letI := seed_indexV u D.n s
  obtain ⟨Y,hs,hy,seed⟩ := c.make_seedV hm J l W q ho orth
  have a := start_roundV hm W ho hs hB
  have b := c.comparator_foilV hm l J W hy move
  refine ⟨Y,descent_of_cleanV ch hm seed a b hN ?_ (fun _ h => h.fitsV) ?_
    (dist_offsetV W t N (rowsV u))⟩
  · intro y h
    letI := Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas.seedPortIdx u D.n s
    obtain ⟨x,hx,fr,d,hc⟩ := h.freshenV hm (Spectator.workshop_smallV D W.pos) D.room b.symm
    obtain ⟨z,hz,d',hc'⟩ := hx.clean_of_freshV hm fr b.symm l.disj
    exact ⟨z,hz,d'.trans d,hc'.trans hc⟩
  · intro z hz i β axis
    obtain ⟨ha,hf⟩ := test i β axis
    exact hz.after_stepV ha hf

end Canvas
end Conjectures.Bsd.ShaAvActivationPrimer.Arch
