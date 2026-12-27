import Conjectures.Bsd.ClosureRadcomJoinVocabW28Reserve.SpineFixed_08_Root
import Conjectures.Bsd.W28P709RoomTask.RoomLift.Projection
import Conjectures.Bsd.W28P709RoomTask.RoomLift.RawLaws
import Conjectures.Bsd.W28P709RoomTask.RoomLift.Representation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C09/Matrix, C10/Actual/RoomService and C09/Stage.
   Scalar pivots and block operations use the existing quaternion matrices. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (EvalTheory)
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomC08Spine (Rotor HasTapes price)
open Filter
open scoped Topology Classical
/- C10/Foliage/Hut. Leaf fees with directed probes. -/
namespace Conjectures.Bsd.SpineP677.C10.Hut
open C09 C09.Raw
local instance {I : Type} (P : Pins I) : Fintype P.J := P.fin
local instance {I : Type} (A : Atom I) : Fintype A.K := A.fin

def toll (x : NW) (p : Pulse) := x.n * (x.indPacket p).comass

lemma toll_nonneg (x p) : 0 ≤ toll x p :=
  mul_nonneg (Nat.cast_nonneg _) (Packet.comass_nonneg _)

lemma toll_zero (x) : toll x 0 = 0 := by simp [toll]

lemma toll_rt {G : QGroup} (x) (p : Pulse) (z : Z G) :
    toll x (p.rt z) = z.R * toll x p := by
  rw [toll, toll, NW.indPacket_rt, Packet.comass_rt, mul_left_comm]

def rate : Fees where
  sprFee q x := x.n * (x.sprPacket q).comass
  indFee s x := toll x (s.val x)
  sprFee_zero := by funext; simp
  indFee_zero := by funext x; exact toll_zero x
  sprFee_nonneg q x := mul_nonneg (Nat.cast_nonneg _) (Packet.comass_nonneg _)
  indFee_nonneg s x := toll_nonneg ..


variable {I : Type} [Fintype I] (x : NW) (A : Atom I)

def width : A.Leaf x.n → ℝ
  | .inl (.inl _, _) => 1
  | .inl (.inr j, _) => rate.sprWidth A.spr j x
  | .inr k => rate.indWidth (A.ind k) x

lemma due (p : I → Pulse) :
    ∑ i, toll x (p i) = ∑ i, (A.probe x p i).mass := by
  simp [toll, Fintype.sum_sum_type, Fintype.sum_prod_type, Atom.probe]

lemma width_paid (p : I → Pulse) :
    width x A = A.leafWidths x p + paid (A.leafEdges x) (A.probe x p) := by
  funext z
  rw [paid, Atom.leafEdges, Edges.fee_add]
  rcases z with (⟨(i|j),k⟩|k)
  · simp [width, Atom.leafWidths, Edges.fee_block_inl]
  · simp [width, Atom.leafWidths, Atom.probe, Edges.fee_eq_comass,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Atom.waves,
      Fees.sprWidth, rate]
  · simp [width, Atom.leafWidths, Atom.eff, Atom.probe, Edges.fee_eq_comass,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Atom.waves,
      Fees.indWidth, rate, toll]
    rw [← add_assoc, sub_add_cancel]

lemma width_net :
    width x A - (A.leafEdges x).fee = A.leafWidths x 0 := by
  rw [width_paid x A 0, paid]
  funext i
  simp


variable {G : QGroup} {a : ℕ} (S : C09.Raw.Sky G a) [S.Basic]

theorem volume (p : I → Pulse) :
    S.irisLen ((A.leafEdges x).profile G) (fins G (A.probe x p)) (width x A) =
      S.v (A.leafEdges x) (A.leafWidths x p) := by
  rw [width_paid x A p, S.irisLen_paid]

theorem capacity (p : I → Pulse) (u : ℝ) :
    S.iris ((A.leafEdges x).profile G) (fins G (A.probe x p)) (width x A)
        (u + ∑ i, toll x (p i)) =
      S.v ((A.leafEdges x).aug (A.probe x p)) (vaug (A.leafWidths x p) u) := by
  rw [width_paid x A p, due x A p, S.iris_paid]

end Conjectures.Bsd.SpineP677.C10.Hut

/- C09/Matrix/Repeat, Iteration and Proof. The pivot calculation uses
   the same quaternion inverse and the same clipped determinant as the sweep. -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky
variable {G : QGroup} {a : ℕ} (S : Sky G a)
variable {I J K L : Type} [Finite I] [Finite J] [Finite K] [Finite L]

private lemma continuous_select (f : I → J) :
    Continuous (fun D : HMat J => D.select f) :=
  continuous_pick f

private lemma select_mono (f : I → J) : Monotone fun D : HMat J => D.select f :=
  fun _ _ h => select_mono_matrix f h

private lemma select_columns (X : QMat I J) (f : K → J) (i : I) (k : K) :
    (X * (QMat.select f).adj) i k = X i (f k) := by
  letI := Fintype.ofFinite J
  simp [QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, mul_ite]

private lemma schur_select (A : HMat I) (X : QMat I J) (D : HMat J) (f : K → J) :
    hmatSchur A (X * (QMat.select f).adj) (D.select f) =
      (hmatSchur A X D).select f := by
  apply HMat.ext
  simp only [hmatSchur, HMat.mat_sub, HMat.mat_pull, HMat.mat_select,
    QMat.adj_mul, QMat.adj_adj, QMat.mul_sub, QMat.sub_mul, QMat.mul_assoc]

private def regroup (I J K : Type) (a : ℕ) :
    (I × Fin a) ⊕ ((J × Fin a) ⊕ K) ≃ (((I ⊕ J) × Fin a) ⊕ K) where
  toFun
    | .inl (i, t) => .inl (.inl i, t)
    | .inr (.inl (j, t)) => .inl (.inr j, t)
    | .inr (.inr k) => .inr k
  invFun
    | .inl (.inl i, t) => .inl (i, t)
    | .inl (.inr j, t) => .inr (.inl (j, t))
    | .inr k => .inr (.inr k)
  left_inv := by rintro (⟨i,t⟩|⟨j,t⟩|k) <;> rfl
  right_inv := by rintro (⟨i|j,t⟩|k) <;> rfl

private lemma regroup_background (B : Edges K Packet) :
    (Edges.block 0 B 0).submatrix (regroup I J K a) =
      Edges.block 0 (Edges.block 0 B 0) 0 := by
  apply Edges.ext
  rintro (⟨i,t⟩|⟨j,t⟩|k) (⟨i',t'⟩|⟨j',t'⟩|k') <;> simp [regroup]

private lemma regroup_block (A : HMat I) (X : QMat I (J ⊕ K)) (D : HMat (J ⊕ K)) :
    let f := Sum.map (Prod.fst : J × Fin a → J) (id : K → K)
    (((hmatBlock A X D).select (Equiv.sumAssoc ..)).select
      (Sum.map Prod.fst id)).select (regroup I J K a) =
    (hmatBlock A (X * (QMat.select f).adj) (D.select f)).select
      (Sum.map Prod.fst id) := by
  apply HMat.ext_apply
  rintro (⟨i,t⟩|⟨j,t⟩|k) (⟨i',t'⟩|⟨j',t'⟩|k') <;>
    simp [regroup, select_columns, -HMat.mat_select]

variable (hrepeat : ∀ {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : HMat (J ⊕ K))
      (f : L → J) (hf : ∀ j, fiberSize f j = a),
    S.center (Edges.block (0 : Edges L Packet) B 0)
      (hmatSelect (I := L ⊕ K) (J := J ⊕ K) (Sum.map f id) D) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D)
include hrepeat

theorem spreadVol_as_center (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = S.center (Edges.block 0 B 0)
      (D.select (Sum.map (Prod.fst : J × Fin a → J) id)) /
      (a.factorial : ℝ) ^ Nat.card J := by
  have h := hrepeat B D (Prod.fst : J × Fin a → J) (by simp)
  unfold hmatSelect at h
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

theorem spreadVol_continuous [S.Laws] (B : Edges K Packet) :
    Continuous (S.spreadVol (J := J) B) := by
  letI := S.base
  rw [funext (S.spreadVol_as_center hrepeat B)]
  exact ((S.continuous_center _).comp (continuous_select _)).div_const _

theorem spreadVol_monotone [S.Laws] (B : Edges K Packet) :
    Monotone (S.spreadVol (J := J) B) := by
  intro D D' h
  rw [S.spreadVol_as_center hrepeat, S.spreadVol_as_center hrepeat]
  exact div_le_div_of_nonneg_right (S.centerLaw_of_laws.center_mono _ (select_mono _ h))
    (by positivity)

theorem spreadVol_empty [S.Laws] [IsEmpty J] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = S.center B (hmatLr D) := by
  letI := S.base
  rw [S.spreadVol_as_center hrepeat, show Nat.card J = 0 from Finite.card_eq_zero_iff.mpr inferInstance, pow_zero, div_one]
  apply S.center_congr (Equiv.emptySum (J × Fin a) K).symm
  · rfl
  · apply HMat.ext_apply
    intro i j
    simp only [entry_select, hmatLr, hmatSelect]
    rfl

omit hrepeat in
theorem spreadVol_full [S.Laws] [IsEmpty K] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = (hmatUl D).detP ^ a := by
  letI := S.base
  rw [spreadVol, S.center_isEmpty, mul_one]

theorem spreadVol_equiv [S.Laws] (B : Edges K Packet) (D : HMat (J ⊕ K))
    (f : I ≃ J) (g : L ≃ K) :
    S.spreadVol (B.submatrix g) (hmatSelect (Sum.map f g) D) = S.spreadVol B D := by
  letI := S.base
  rw [S.spreadVol_as_center hrepeat, S.spreadVol_as_center hrepeat, Nat.card_congr f]
  congr 1
  symm
  apply S.center_congr (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin a))) g)
  · apply Edges.ext
    rintro (_|_) (_|_) <;> simp
  · apply HMat.ext_apply
    rintro (_|_) (_|_) <;> simp only [hmatSelect, entry_select] <;> rfl

/-- The same repeated center can be evaluated in one group or in two stages.
This gives Schur elimination without a nondegeneracy hypothesis on A. -/
theorem spreadVol_elim_of_repeat [S.Laws] (B : Edges K Packet)
    (A : HMat I) (X : QMat I (J ⊕ K)) (D : HMat (J ⊕ K)) :
    S.spreadVol B (hmatSelect (Equiv.sumAssoc I J K) (hmatBlock A X D)) =
      A.detP ^ a * S.spreadVol B (hmatSchur A X D) := by
  letI := S.base
  let f := Sum.map (Prod.fst : J × Fin a → J) (id : K → K)
  have h := hrepeat (Edges.block (0 : Edges (J × Fin a) Packet) B 0)
    (hmatBlock A (X * (QMat.select f).adj) (D.select f))
    (Prod.fst : I × Fin a → I) (by simp)
  unfold hmatSelect at h
  rw [S.spreadVol_block, schur_select] at h
  rw [S.spreadVol_as_center hrepeat, S.spreadVol_as_center hrepeat]
  unfold hmatSelect
  rw [← S.center_reindex _ _ (regroup I J K a), regroup_background, regroup_block,
    h, Nat.card_sum, pow_add]
  unfold f
  field_simp

theorem matrixLaw_of_repeat_expand [S.Laws]
    (hexpand : ∀ {J K : Type} [Finite J] [Finite K]
      (D : HMat (J ⊕ K)) {ε : ℝ} (hε : 0 < ε),
    ∃ m : ℕ, ∀ D' : HMat (J ⊕ K),
      (∀ i j, ‖D' i j - D i j‖ < (m + 1 : ℝ)⁻¹) →
      ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      (∀ j, (∀ i, D (.inl j) i = (1 : HMat (J ⊕ K)) (.inl j) i) ∨ m ≤ fiberSize f j) →
      |S.center (Edges.block (0 : Edges L Packet) B 0) (expandMat a f D') -
        S.spreadVol B D| < ε) : S.MatrixLaw where
  toCenterLaw := S.centerLaw_of_laws
  center_repeat := hrepeat
  center_expand := hexpand
  continuous_spreadVol B D _ hε :=
    continuous_entries_bound (S.spreadVol_continuous hrepeat B) D _ hε
  spreadVol_mono := S.spreadVol_monotone hrepeat
  spreadVol_reindex := S.spreadVol_equiv hrepeat
  spreadVol_elim := S.spreadVol_elim_of_repeat hrepeat
  spreadVol_no_spread := S.spreadVol_empty hrepeat
  spreadVol_all_spread := S.spreadVol_full


omit hrepeat

private lemma one_quad (x : QCol I) : (1 : HMat I).quad x = ∑ᶠ i, ‖x i ()‖ ^ 2 := by
  rw [HMat.quad, HMat.mat_one, QMat.mul_one, QMat.tr_mul_comm]
  exact trace_col x

private lemma small_quad {D : HMat I} {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i j, ‖D i j‖ ≤ δ) : D ≤ ((Nat.card I : ℝ) * δ) • (1 : HMat I) := by
  letI := Fintype.ofFinite I
  apply HMat.le_iff.mpr
  intro x
  rw [HMat.smul_quad, one_quad, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  let v := fun i => ‖x i ()‖
  have hq (z : ℍ) : z.re ≤ ‖z‖ := by
    simpa [Quaternion.inner_def] using real_inner_le_norm z (1 : ℍ)
  rw [HMat.quad, QMat.tr_fintype, Fintype.sum_unique]
  apply le_trans (hq _)
  simp only [QMat.mul_apply_fintype, QMat.adj_apply, Finset.sum_mul]
  calc
    _ ≤ ∑ j, ∑ i, ‖star (x i ()) * D i j * x j ()‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j, ∑ i, (δ / 2) * (v i ^ 2 + v j ^ 2) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_mul, Quaternion.norm_star]
      change v i * _ * v j ≤ _
      have hi : 0 ≤ v i := norm_nonneg _
      have hj : 0 ≤ v j := norm_nonneg _
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h i j) hi) hj).trans
      nlinarith only [mul_nonneg hd (sq_nonneg (v i - v j))]
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, v]
      ring

private lemma expand_mono (f : L → J) :
    Monotone (expandMat (K := K) a f) := by
  letI := Fintype.ofFinite (L ⊕ K)
  let w : L ⊕ K → ℝ := Sum.elim (fun l => amplitude f (f l)) (fun _ => 1)
  let g := Sum.map f (id : K → K)
  intro D E he
  have hh : expandMat a f E - expandMat a f D =
      ((E - D).select g).push (HMat.diag w).mat := by
    apply HMat.ext_apply
    intro i j
    rw [push_diag]
    rcases i with i|i <;> rcases j with j|j <;>
      simp [w, g, -HMat.mat_select, expandMat_inl_inl, expandMat_inl_inr,
        expandMat_inr_inl, expandMat_inr_inr, smul_sub, mul_comm] <;> abel
  rw [← sub_nonneg, hh]
  have h0 := select_mono g (sub_nonneg.mpr he)
  have e0 : (0 : HMat (J ⊕ K)).select g = 0 := by
    apply HMat.ext_apply; intro i j; rw [entry_select]; rfl
  dsimp only at h0
  rw [e0] at h0
  apply HMat.nonneg_iff.mpr
  intro x
  simpa [HMat.quad, QMat.mul_assoc] using
    HMat.quad_nonneg h0 ((HMat.diag w).mat.adj * x)

private theorem amplitude_sum (f : L → J) :
    ∑ᶠ l, amplitude f (f l) ^ 2 ≤ (Nat.card J : ℝ) := by
  letI := Fintype.ofFinite L
  letI := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise f]
  calc
    _ ≤ ∑ _j : J, (1 : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp_rw [show ∀ l : {l // f l = j}, f l.val = j from fun l => l.2]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      change (fiberSize f j : ℝ) * amplitude f j ^ 2 ≤ 1
      rw [amplitude, inv_pow, Real.sq_sqrt (by positivity)]
      exact mul_inv_le_one
    _ = _ := by simp [Nat.card_eq_fintype_card]

private theorem expand_tr (D E : HMat (J ⊕ K)) (f : L → J)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, D.diagonal i - E.diagonal i ≤ δ) :
    (expandMat a f D - expandMat a f E).tr ≤ (Nat.card (J ⊕ K) : ℝ) * δ := by
  letI := Fintype.ofFinite L
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  rw [HMat.tr, QMat.tr_fintype, Fintype.sum_sum_type, Nat.card_sum, Nat.cast_add, add_mul]
  refine add_le_add ?_ ?_
  · have he : (∑ l, amplitude f (f l) ^ 2) ≤ (Nat.card J : ℝ) := by
      simpa only [finsum_eq_sum_of_fintype] using amplitude_sum f
    apply le_trans _ (mul_le_mul_of_nonneg_right he hδ)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    simpa [expandMat_inl_inl, HMat.diagonal, pow_two, mul_sub] using
      mul_le_mul_of_nonneg_left (h (.inl (f l))) (sq_nonneg (amplitude f (f l)))
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => ?_
    simpa [expandMat_inr_inr, HMat.diagonal] using h (.inr k)

private def ceilingCost (a : ℕ) (D : HMat (J ⊕ K)) : ℝ :=
  Real.exp ((Nat.card K : ℝ) * (a - 1 : ℝ) +
    a * ((Nat.card (J ⊕ K) : ℝ) * (∑ᶠ i, |D.diagonal i|)))

private lemma budget_expand (ha : 0 < a) (D : HMat (J ⊕ K)) (f : L → J) :
    budget (widths a (expandMat a f (D + 1))) ≤ ceilingCost a D := by
  letI := Fintype.ofFinite L
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  let δ := ∑ᶠ i, |D.diagonal i|
  have hd : 0 ≤ δ := by unfold δ; rw [finsum_eq_sum_of_fintype]; positivity
  have h := expand_tr (a := a) (D + 1) 1 f hd (fun i => by
    simp only [HMat.diagonal, HMat.mat_add, QMat.add_apply, Quaternion.re_add, add_sub_cancel_right]
    unfold δ
    rw [finsum_eq_sum_of_fintype]
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D.diagonal i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have h1 : (∑ i, (widths a (expandMat a f (1 : HMat (J ⊕ K))) i - 1)) =
      (Nat.card K : ℝ) * (a - 1 : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp [widths_apply, HMat.diagonal, expandMat_inl_inl, expandMat_inr_inr,
      QMat.one_apply, Nat.card_eq_fintype_card, ha.ne']
    ring
  unfold ceilingCost budget
  rw [Real.exp_le_exp, finsum_eq_sum_of_fintype, ← h1]
  apply sub_le_iff_le_add'.mp
  rw [← Finset.sum_sub_distrib]
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) a)
  rw [HMat.tr, QMat.tr_fintype, Finset.mul_sum] at hh
  simpa only [widths_apply, HMat.diagonal, HMat.mat_sub, QMat.sub_apply, Quaternion.re_sub,
    sub_sub_sub_cancel_right, mul_sub, δ] using hh



/-- The entry tolerance is chosen before the background and the leaf set.
The normalized amplitudes keep the trace bound independent of the number of leaves. -/
theorem equicontinuous_expand [S.Laws] (D : HMat (J ⊕ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : HMat (J ⊕ K), (∀ i j, ‖E i j - D i j‖ < δ) →
      ∀ {L : Type} [Finite L] (f : L → J) (B : Edges (L ⊕ K) Packet),
      |S.center B (expandMat a f E) - S.center B (expandMat a f D)| < ε := by
  let hC := S.centerLaw_of_laws
  let n : ℝ := Nat.card (J ⊕ K)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let M := Real.exp 1 * a * (n * 2) * ceilingCost a D
  have hM : 0 ≤ M := by unfold M ceilingCost; positivity
  let t := min 1 (ε / (M + 1))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hmt : M * t < ε := by
    calc
      _ < (M + 1) * t := by linarith
      _ ≤ ε := (le_div_iff₀' (by positivity : 0 < M + 1)).mp (min_le_right _ _)
  let δ := t / (n + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro E he L _ f B
  have hi : (0 : HMat (J ⊕ K)) ≤ 1 := by
    apply HMat.nonneg_iff.mpr
    intro x
    letI := Fintype.ofFinite (J ⊕ K)
    rw [one_quad, finsum_eq_sum_of_fintype]
    positivity
  have hh : ((Nat.card (J ⊕ K) : ℝ) * δ) • (1 : HMat (J ⊕ K)) ≤ t • 1 := by
    apply HMat.le_iff.mpr
    intro x
    rw [HMat.smul_quad, HMat.smul_quad]
    have hnd : n * δ ≤ t :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : n ≤ n+1) hδ.le).trans_eq
        (mul_div_cancel₀ t (by positivity : n+1 ≠ 0))
    exact mul_le_mul_of_nonneg_right hnd (HMat.quad_nonneg hi x)
  have hed : E - D ≤ t • (1 : HMat (J ⊕ K)) :=
    (small_quad hδ.le (D := E-D) (fun i j => (he i j).le)).trans hh
  have hde : D - E ≤ t • (1 : HMat (J ⊕ K)) :=
    (small_quad hδ.le (D := D-E) (fun i j => by
      rw [HMat.mat_sub, QMat.sub_apply, norm_sub_rev]; exact (he i j).le)).trans hh
  let X := D - t • (1 : HMat (J ⊕ K))
  let Y := D + t • (1 : HMat (J ⊕ K))
  have he1 : X ≤ E := sub_le_comm.mp hde
  have he2 : E ≤ Y := sub_le_iff_le_add'.mp hed
  have hd1 : X ≤ D := sub_le_self _ (smul_nonneg ht.le hi)
  have hd2 : D ≤ Y := le_add_of_nonneg_right (smul_nonneg ht.le hi)
  have hy : Y ≤ D + 1 := by
    apply add_le_add_right
    apply HMat.le_iff.mpr
    intro x
    rw [HMat.smul_quad]
    exact mul_le_of_le_one_left (HMat.quad_nonneg hi x) ht1
  have hyb : budget (widths a (expandMat a f Y)) ≤ ceilingCost a D := by
    apply le_trans _ (budget_expand hC.raw_laws.toBasic.pos' D f)
    apply budget_mono
    intro i
    rw [widths_apply, widths_apply, ← pivot_quad, ← pivot_quad]
    exact mul_le_mul_of_nonneg_left (HMat.quad_le (expand_mono f hy) _) (Nat.cast_nonneg _)
  have htr : (expandMat a f Y - expandMat a f X).tr ≤ n * (2*t) := by
    apply expand_tr _ _ _ (by positivity)
    intro i
    simp [Y, X, HMat.diagonal, QMat.one_apply]
    linarith
  have hdiff : S.center B (expandMat a f Y) - S.center B (expandMat a f X) < ε := by
    apply lt_of_le_of_lt (hC.center_sub_le B (expand_mono f (hd1.trans hd2)))
    apply lt_of_le_of_lt _ hmt
    have hb : 0 ≤ budget (widths a (expandMat a f Y)) := (Real.exp_pos _).le
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ Real.exp 1 * a)) hb).trans
    apply (mul_le_mul_of_nonneg_left hyb (by positivity)).trans
    unfold M
    exact le_of_eq (by ring)
  rw [abs_sub_lt_iff]
  exact ⟨lt_of_le_of_lt (sub_le_sub (hC.center_mono B (expand_mono f he2))
    (hC.center_mono B (expand_mono f hd1))) hdiff,
    lt_of_le_of_lt (sub_le_sub (hC.center_mono B (expand_mono f hd2))
    (hC.center_mono B (expand_mono f he1))) hdiff⟩

theorem locally_expand [S.Laws] (D : HMat (J ⊕ K))
    (pointwise : ∀ {ε : ℝ}, 0 < ε →
      ∃ m : ℕ, ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
        (∀ j, (∀ i, (D-1) (.inl j) i = 0) ∨ m ≤ fiberSize f j) →
        dist (S.center (Edges.block 0 B 0) (expandMat a f D)) (S.spreadVol B D) < ε)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ D' : HMat (J ⊕ K),
      (∀ i j, ‖D' i j - D i j‖ < (m + 1 : ℝ)⁻¹) →
      ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      (∀ j, (∀ i, D (.inl j) i = (1 : HMat (J ⊕ K)) (.inl j) i) ∨ m ≤ fiberSize f j) →
      |S.center (Edges.block (0 : Edges L Packet) B 0) (expandMat a f D') -
        S.spreadVol B D| < ε := by
  obtain ⟨m, hm⟩ := pointwise (half_pos he)
  obtain ⟨δ, hδ, hd⟩ := S.equicontinuous_expand D (half_pos he)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨max m k, ?_⟩
  intro D' hD B L _ f hf
  have hh : (↑(max m k) + 1 : ℝ)⁻¹ < δ := by
    rw [← one_div]
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (le_max_right m k)) 1)) hk
  have h1 := hd D' (fun i j => (hD i j).trans hh) f (Edges.block 0 B 0)
  have h2 := hm B f (fun j => (hf j).imp
    (fun h i => sub_eq_zero.mpr (h i)) ((le_max_left _ _).trans))
  rw [← Real.dist_eq] at h1 ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))


end Conjectures.Bsd.SpineP677.C09.Raw.Sky
namespace Conjectures.Bsd.SpineP677.C09
open Raw

variable {I J K L : Type} {a : ℕ}
namespace Raw.Sky
open Foam
open Conjectures.Bsd.SpineP677.C10.Sweep (detP_unit scalar_inv)
variable {G : QGroup} (S : Sky G a)
variable [Finite I] [Finite J] [Finite K] [Finite L]

private lemma cap_upper (ha : 0 < a) (D : HMat (J ⊕ K)) (f : L → J) :
    cap a (expandMat a f D) ≤ Real.log (ceilingCost a (D-1)) := by
  have h := budget_expand ha (D-1) f
  rw [sub_add_cancel] at h
  have h := Real.log_le_log (Real.exp_pos _) h
  letI := Fintype.ofFinite (L ⊕ K)
  simpa only [budget, Real.log_exp, cap, widths_apply, HMat.diagonal, HMat.tr,
    QMat.tr_fintype, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib,
    Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.mul_sum] using h

private lemma liftCol_bound (f : L → J) (x : QCol (J ⊕ K)) :
    (liftCol f x).cov.tr ≤ (Nat.card (J ⊕ K) : ℝ) * x.cov.tr := by
  letI := Fintype.ofFinite J
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite L
  have one (i : J ⊕ K) : ‖x i ()‖ ^ 2 ≤ x.cov.tr := by
    rw [trace_col, finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum (f := fun j => ‖x j ()‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  rw [trace_col, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Nat.card_sum, Nat.cast_add, add_mul]
  refine add_le_add ?_ ?_
  · have he : (∑ l, amplitude f (f l) ^ 2) ≤ (Nat.card J : ℝ) := by
      simpa only [finsum_eq_sum_of_fintype] using amplitude_sum f
    apply le_trans _ (mul_le_mul_of_nonneg_right he (trace_nonneg (col_positive x)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    simpa [liftCol, norm_smul, mul_pow] using mul_le_mul_of_nonneg_left
      (one (.inl (f l))) (sq_nonneg (amplitude f (f l)))
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k _ => one (.inr k)

private lemma ul_pivot (D : HMat (J ⊕ K)) (j : J) :
    hmatUl (D.select (oneEquiv K j)) = pivot D j • (1 : HMat Unit) := by
  apply HMat.ext_apply
  rintro ⟨⟩ ⟨⟩
  simp [hmatUl, hmatSelect, -HMat.mat_select, QMat.one_apply, oneEquiv,
    ← Quaternion.coe_mul_eq_smul, pivot_apply]

private lemma clipped_scalar (d : ℝ) : (d • (1 : HMat Unit)).detP = max d 0 := by
  rcases le_or_gt d 0 with h|h
  · rw [max_eq_right h, HMat.detP_of_not_posDef]
    intro hp
    have hu : (QMat.unitCol () : QCol Unit) ≠ 0 := by
      intro h0
      have e := congrArg (fun v : QCol Unit => v () ()) h0
      simp [QMat.unitCol, QMat.single_apply] at e
    have he := hp hu
    rw [pivot_quad] at he
    simp [HMat.diagonal, QMat.one_apply] at he
    exact h.not_gt he
  · rw [max_eq_left h.le, detP_unit h]

private lemma block_parts (D : HMat (I ⊕ K)) :
    hmatBlock (hmatUl D) (hmatUr D) (hmatLr D) = D := by
  apply HMat.ext_apply
  rintro (i|i) (j|j) <;> simp [hmatUl, hmatUr, hmatLr, hmatSelect, -HMat.mat_select, HMat.star_apply]

variable [S.Laws]
variable (hrepeat : ∀ {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : HMat (J ⊕ K))
      (f : L → J) (hf : ∀ j, fiberSize f j = a),
    S.center (Edges.block (0 : Edges L Packet) B 0)
      (hmatSelect (I := L ⊕ K) (J := J ⊕ K) (Sum.map f id) D) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D)
include hrepeat


omit hrepeat [S.Laws] in
private lemma scalar_schur {c : ℝ} (hc : c ≠ 0) (U : QMat Unit I) (C : HMat I) :
    hmatSchur (c • (1 : HMat Unit)) U C = C - c⁻¹ • U.adj.cov := by
  apply HMat.ext_apply
  intro i j
  simp [hmatSchur, scalar_inv hc, QMat.mul_apply_fintype, QMat.one_apply,
    smul_mul_assoc, mul_smul_comm]

omit hrepeat [S.Laws] in
private lemma assemble_first (D : HMat (J ⊕ K)) (j : J) :
    let E := D.select (oneEquiv K j)
    hmatSelect (Equiv.sumAssoc ..) (hmatBlock (hmatUl E) (hmatUr E) (hmatLr E)) =
      hmatSelect (Sum.map (firstEquiv j) (Equiv.refl K)) D := by
  dsimp only [hmatSelect]
  rw [block_parts]
  apply HMat.ext_apply
  rintro ((i|i)|i) ((k|k)|k) <;>
    simp only [entry_select, oneEquiv] <;> rfl

set_option maxHeartbeats 550000 in
private theorem spread_rest (B : Edges K Packet) (D : HMat (J ⊕ K)) (j : J) :
    S.spreadVol B D =
      max (pivot D j) 0 ^ a * S.spreadVol B (rest D j) := by
  let E := D.select (oneEquiv K j)
  let A := hmatUl E
  let X := hmatUr E
  let C := hmatLr E
  have h := S.spreadVol_elim_of_repeat hrepeat B A X C
  have e := assemble_first D j
  have he := S.spreadVol_equiv hrepeat B D (firstEquiv j) (Equiv.refl K)
  rw [show B.submatrix (Equiv.refl K) = B by apply Edges.ext; intros; rfl] at he
  rw [e, he] at h
  have hp : A = pivot D j • (1 : HMat Unit) := ul_pivot D j
  rw [hp, clipped_scalar] at h
  refine h.trans ?_
  by_cases h0 : pivot D j = 0
  · rw [h0, max_self, zero_pow S.pos.ne', zero_mul, zero_mul]
  exact congrArg (fun T => max (pivot D j) 0 ^ a * S.spreadVol B T)
    (scalar_schur h0 X C)

omit hrepeat in
private theorem center_fiber (B : Edges K Packet) (M : HMat (L ⊕ K))
    (f : L → J) (j : J) :
    S.center (Edges.block 0 B 0) M =
      S.center (Edges.block 0 (Edges.block 0 B 0) 0) (M.select (fiberEquiv K f j)) := by
  letI := S.base
  apply S.center_congr (fiberEquiv K f j) _ rfl
  apply Edges.ext; rintro (_|_|_) (_|_|_) <;> simp [fiberEquiv]

/- The leaf estimate is uniform in all finite backgrounds and slot dimensions.
The squared column norm is written as the trace of its covariance. -/
variable (hleaves : ∀ (M b d : ℝ) {ε : ℝ}, 0 < ε →
    ∃ m : ℕ, ∀ {I J : Type} [Finite I] [Finite J]
      (B : Edges I Packet) (D : HMat I) (x : QCol I),
      ((d = 1 ∧ x = 0) ∨ m ≤ Nat.card J) →
      cap a D ≤ M → x.cov.tr ≤ b →
      dist (S.center (B.block 0 0)
        (foam a D x (leaf J (Nat.card J : ℝ)⁻¹) (d-1)))
        (max d 0 ^ a * S.center B (D - d⁻¹ • x.cov)) < ε)

include hleaves

omit hrepeat in
private theorem expand_rest (D : HMat (J ⊕ K)) (j : J)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      ((∀ i, (D-1) (.inl j) i = 0) ∨ m ≤ fiberSize f j) →
      dist (S.center (Edges.block 0 B 0) (expandMat a f D))
        (max (pivot D j) 0 ^ a *
          S.center (Edges.block 0 B 0) (expandMat a (cutFiber f j) (rest D j))) < ε := by
  letI := S.base
  obtain ⟨m, hm⟩ := hleaves (Real.log (ceilingCost a (tailMat D j - 1)))
    (Nat.card ({i // i ≠ j} ⊕ K) * (wire D j).cov.tr) (pivot D j) he
  refine ⟨m, ?_⟩
  intro B L _ f h
  rw [S.center_fiber _ _ f j]
  have e := S.center_congr (B := Edges.block 0 (Edges.block 0 B 0) 0)
    (B' := (Edges.block 0 B 0).block 0 0)
    (Equiv.sumComm ..) (by
      apply Edges.ext; rintro (_|_) (_|_) <;> simp)
    (Foam.split (a := a) f D j)
  rw [e, rest, expand_sub_cov]
  refine hm _ _ _ ?_ (cap_upper S.pos _ _) (liftCol_bound _ _)
  rcases h with h | h
  · obtain ⟨h1, h0⟩ := pivot_idle D j h
    refine .inl ⟨h1, ?_⟩
    rw [h0]
    apply QMat.ext
    rintro (i|i) ⟨⟩ <;> simp [liftCol]
  exact .inr h

private theorem pointwise_expand (D : HMat (J ⊕ K)) {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ (B : Edges K Packet) {L : Type} [Finite L] (f : L → J),
      (∀ j, (∀ i, (D-1) (.inl j) i = 0) ∨ m ≤ fiberSize f j) →
      dist (S.center (Edges.block 0 B 0) (expandMat a f D))
        (S.spreadVol B D) < ε := by
  induction hcard : Nat.card J generalizing J ε with
  | zero =>
    have : IsEmpty J := Finite.card_eq_zero_iff.mp hcard
    refine ⟨0, ?_⟩
    intro B L _ f _
    have : IsEmpty L := Function.isEmpty f
    letI := S.base
    rw [S.spreadVol_empty hrepeat]
    have heq : S.center (Edges.block 0 B 0) (expandMat a f D) =
        S.center B (hmatLr D) := by
      apply S.center_congr (Equiv.emptySum L K).symm
      · rfl
      · apply HMat.ext_apply
        intro i j
        rw [entry_select]
        exact (entry_select D Sum.inr i j).symm
    rwa [heq, dist_self]
  | succ n ih =>
    obtain ⟨j⟩ : Nonempty J := Finite.card_pos_iff.mp (by omega)
    have hc : Nat.card {i // i ≠ j} = n := by have := card_ne j; omega
    let c := max (pivot D j) 0 ^ a
    have hc0 : 0 ≤ c := pow_nonneg (le_max_right ..) _
    obtain ⟨m1, h1⟩ := S.expand_rest hleaves D j (half_pos he)
    obtain ⟨m2, h2⟩ := ih (rest D j) (show 0 < ε/2/(c+1) by positivity) hc
    refine ⟨max m1 m2, ?_⟩
    intro B L _ f hf
    specialize h1 B f ((hf j).imp_right ((le_max_left ..).trans))
    specialize h2 B (cutFiber f j) (fun i => (hf i.val).imp (rest_idle D j i)
      (by rw [fiberSize_cutFiber]; exact (le_max_right ..).trans))
    rw [S.spread_rest hrepeat B D j]
    apply lt_of_le_of_lt (dist_triangle _ _ _)
    rw [← add_halves ε]
    refine add_lt_add h1 ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, abs_of_nonneg hc0]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show c ≤ c+1 from le_add_of_nonneg_right zero_le_one) dist_nonneg) ?_
    exact (lt_div_iff₀' (by positivity)).mp h2


theorem matrixLaw_of_repeat_leaves : S.MatrixLaw :=
  S.matrixLaw_of_repeat_expand hrepeat (fun D _ hε =>
    S.locally_expand D (fun he => S.pointwise_expand hrepeat hleaves D he) hε)

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open SpineP677 SpineP677.C09
open Conjectures.Bsd.LowerWaveFV1 (PacketBound)

/-- The analytic task takes its collision and energy terms from the two
already proved components. All worlds, rotors and packet bounds are retained. -/
theorem roomTask_of_actual
    (provide : ∀ [EvalTheory] [UPTheory]
        {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [Monster W] [W.Scaled] [W.TorComplete]
        {G : QGroup}, G.Full → ∀ (R : Rotor W G) [R.Law] [HasTapes R]
        {a : ℕ}, 0 < a → PacketBound a (price R).cost →
          ∃ r : C10.Room W G a, r.Φ = R.action ∧ r.Actual ∧ r.sky.MatrixLaw) :
    SpineP677.RoomTask := by
  apply roomTask_iff_lift.mpr
  intro ev up W _ _ _ _ _ _ G hG R _ _ a ha hp
  obtain ⟨r, eq, actual, hM⟩ := provide hG R ha hp
  letI := actual
  exact ⟨r, eq, r.good_of_matrix hM⟩

/-- Reduction at the level of the raw projections and finite leaf systems.
The matrix proof is needed only for the sky actually realized at the rotor. -/
theorem roomTask_of_raw
    (provide : ∀ [EvalTheory] [UPTheory]
        {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [Monster W] [W.Scaled] [W.TorComplete]
        {G : QGroup}, G.Full → ∀ (R : Rotor W G) [R.Law] [HasTapes R]
        {a : ℕ}, 0 < a → PacketBound a (price R).cost →
          ∃ r : C10.Room W G a, r.Φ = R.action ∧ r.Actual ∧
            r.sky.Basic ∧ r.sky.ShrinkLaw ∧ r.sky.Wing ∧ r.sky.Zip ∧
            r.sky.TwoRaw ∧ r.sky.SplitRaw ∧ r.sky.DoubleRaw ∧ r.sky.ThreeRaw ∧
            r.sky.InternalRaw ∧ (r.sky.CenterLaw → r.sky.MatrixLaw)) :
    SpineP677.RoomTask := by
  apply roomTask_of_actual
  intro ev up W _ _ _ _ _ _ G hG R _ _ a ha hp
  obtain ⟨r, eq, actual, basic, shrink, wing, zip, two, split, dbl, trio, int, matrix⟩ :=
    provide hG R ha hp
  letI := basic
  letI := shrink
  letI := wing
  letI := zip
  letI := r.sky.laws_raw two split dbl trio int
  exact ⟨r, eq, actual, matrix r.sky.centerLaw_of_laws⟩


open SpineP677.C09.Raw SpineP677.C09.Foam in
/-- The reduction uses the full raw laws, the exact repeat evaluation,
the single-group leaf bound and finite realization. The matrix law,
the spread sweep and all limiting kit fields are consequences. -/
theorem roomTask_of_repeat_leaves
    (provide : ∀ [EvalTheory] [UPTheory]
        {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [Monster W] [W.Scaled] [W.TorComplete]
        {G : QGroup}, G.Full → ∀ (R : Rotor W G) [R.Law] [HasTapes R]
        {a : ℕ}, 0 < a → PacketBound a (price R).cost →
          ∃ r : C10.Room W G a, r.Φ = R.action ∧ r.Actual ∧ r.sky.Laws ∧
          (∀ {J K L : Type} [Finite J] [Finite K] [Finite L]
              (B : Edges K Packet) (D : HMat (J ⊕ K))
              (f : L → J) (hf : ∀ j, fiberSize f j = a),
            r.sky.center (Edges.block (0 : Edges L Packet) B 0)
              (hmatSelect (I := L ⊕ K) (J := J ⊕ K) (Sum.map f id) D) =
              (a.factorial : ℝ) ^ Nat.card J * r.sky.spreadVol B D) ∧
          (∀ (M b d : ℝ) {ε : ℝ}, 0 < ε →
            ∃ m : ℕ, ∀ {I J : Type} [Finite I] [Finite J]
              (B : Edges I Packet) (D : HMat I) (x : QCol I),
              ((d = 1 ∧ x = 0) ∨ m ≤ Nat.card J) →
              cap a D ≤ M → x.cov.tr ≤ b →
              dist (r.sky.center (B.block 0 0)
                (foam a D x (leaf J (Nat.card J : ℝ)⁻¹) (d-1)))
                (max d 0 ^ a * r.sky.center B (D - d⁻¹ • x.cov)) < ε)) :
    SpineP677.RoomTask := by
  apply roomTask_of_actual
  intro ev up W _ _ _ _ _ _ G hG R _ _ a ha hp
  obtain ⟨r, eq, actual, laws, hrepeat, hleaves⟩ := provide hG R ha hp
  letI := laws
  exact ⟨r, eq, actual, r.sky.matrixLaw_of_repeat_leaves hrepeat hleaves⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C09/Matrix/Transport, Pivot and UniformLoss. Squared norms are covariance traces. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Topology Classical
namespace Conjectures.Bsd.SpineP677.C09
open Raw
variable {G : QGroup} {a : ℕ} {I J K : Type}

namespace Raw.Sky
open Foam
variable (S : Sky G a) [S.BaseLaw]

theorem center_le_of_cap [Finite I] (B : Edges I Packet) {D : HMat I} {M : ℝ}
    (h : cap a D ≤ M) : S.center B D ≤ Real.exp M :=
  (S.center_le_budget B D).trans (budget_le h)

theorem secant_cov_backward [Finite I] (B : Edges I Packet)
    (D : HMat I) (x : QCol I) {s : ℝ} (hs : 0 ≤ s) :
    S.center B D - S.center B (D - s • x.cov) ∈
      Set.Icc (s * S.rate B (D - s • x.cov) x) (s * S.rate B D x) := by
  simpa using S.centerLaw_of_laws.secant_cov B (D - s • x.cov) x hs

private theorem sparse (M b : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {I : Type} [Fintype I] (B : Edges I Packet)
      (D : HMat I) (x : QCol I), cap a D ≤ M → (∑ i, ‖x i ()‖) ≤ b →
      S.center B D - S.center B (D - s • x.cov) ≤
        s * S.loss B D x t + ε := by
  obtain ⟨η, hη, herr⟩ : ∃ η : ℝ, 0 < η ∧
      s * (η * Real.exp M) + Real.exp 1 * a * (η * b) * Real.exp M < ε := by
    let f (η : ℝ) := s * (η * Real.exp M) + Real.exp 1 * a * (η * b) * Real.exp M
    have h : Continuous f := by fun_prop
    have hf : f 0 < ε := by simpa [f]
    exact ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
      ((h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually (gt_mem_nhds hf))).exists
  obtain ⟨T, hT, h⟩ := S.centerLaw_of_laws.rate_le_loss_add b hη
  filter_upwards [eventually_ge_atTop T] with t ht
  intro I _ B D x hD hx
  let d := HMat.diag (fun i => ‖x i ()‖)
  let A := D - η • d
  have hA : A ≤ D := sub_le_self _ (smul_nonneg hη.le
    (diag_positive (fun _ => norm_nonneg _)))
  have hr : S.rate B A x ≤ S.loss B D x t + η * Real.exp M := by
    refine (h B A x hx).trans ?_
    rw [show A + η • d = D from sub_add_cancel ..]
    exact add_le_add (S.centerLaw_of_laws.loss_mono_width B D x hT.le ht)
      (mul_le_mul_of_nonneg_left (budget_le ((cap_mono a hA).trans hD)) hη.le)
  have hc : S.center B A - S.center B (D - s • x.cov) ≤
      s * (S.loss B D x t + η * Real.exp M) :=
    calc
      _ ≤ S.center B A - S.center B (A - s • x.cov) :=
        sub_le_sub_left (S.centerLaw_of_laws.center_mono _ (sub_le_sub_right hA _)) _
      _ ≤ _ := (S.secant_cov_backward B A x hs.le).2.trans
        (mul_le_mul_of_nonneg_left hr hs.le)
  have hd : S.center B D - S.center B A ≤ Real.exp 1 * a * (η * b) * Real.exp M := by
    refine (S.centerLaw_of_laws.center_sub_le B hA).trans ?_
    rw [show D - A = η • d from sub_sub_cancel .., trace_smul, trace_diag]
    apply (mul_le_mul_of_nonneg_left (budget_le hD) _).trans
    · gcongr
    exact mul_nonneg (by positivity) (mul_nonneg hη.le
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  linarith only [hc, hd, herr]



/- C09/Matrix/UniformLoss -/
open Conjectures.Bsd.SpineP677.C10.Sweep (detP_unit scalar_inv)

private def framed (J : Type) [Finite I] [Finite J] (D : HMat I) (X : QCol I) :
    HMat (I ⊕ J) :=
  hmatBlock (D + X.cov) (X * (onesCol J).adj) (onesCol J).cov

private def rcol (I J : Type) [Finite I] [Finite J] (u : ℝ) : QCol (I ⊕ J) :=
  qmatVcat 0 ((-u) • onesCol J)

variable (hrepeat : ∀ {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : HMat (J ⊕ K))
      (f : L → J) (hf : ∀ j, fiberSize f j = a),
    S.center (Edges.block (0 : Edges L Packet) B 0)
      (hmatSelect (I := L ⊕ K) (J := J ⊕ K) (Sum.map f id) D) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D)

include hrepeat in
private theorem center_frame [Finite I] [Finite J] (B : Edges I Packet)
    (D : HMat I) (X : QCol I) (hj : Nat.card J = a) :
    S.center (B.block 0 0) (framed J D X) = S.center B D * a.factorial := by
  let A := hmatBlock (1 : HMat Unit) X.adj (D + X.cov)
  have h := hrepeat B A (fun _ : J => ()) (by
    intro j
    cases j
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))).trans hj)
  have h1 : (1 : HMat Unit).detP = 1 := by simpa using detP_unit one_pos
  have hi : (Conjectures.Bsd.RadcomC14C15A.hmatInv (1 : HMat Unit)).mat = 1 := by
    simpa using scalar_inv one_ne_zero
  have he : hmatSchur 1 X.adj (D + X.cov) = D := by
    apply HMat.ext
    simp [hmatSchur, hi]
  unfold A at h
  rw [S.spreadVol_block, h1, he, one_pow, one_mul,
    Nat.card_unique, pow_one, mul_comm] at h
  refine Eq.trans ?_ h
  apply S.center_congr (Equiv.sumComm J I)
  · apply Edges.ext; rintro (_|_) (_|_) <;> simp
  · apply HMat.ext_apply
    rintro (_|_) (_|_) <;>
      simp [hmatSelect, framed, -HMat.mat_select, QMat.one_apply, QMat.mul_apply_fintype]

private theorem frame_le [Finite I] [Finite J] (D : HMat I) (X : QCol I)
    (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    framed J D X - s • (rcol I J u).cov ≤
      framed J (D - s • (u • X).cov) ((1 + s * u^2) • X) := by
  let q := s * u^2
  let P := (qmatVcat X (onesCol J)).cov
  let T := (qmatVcat X (0 : QCol J)).cov
  have e : framed J (D - s • (u • X).cov) ((1 + s * u^2) • X) =
      framed J D X - s • (rcol I J u).cov + (q • P + q^2 • T) := by
    apply HMat.ext_apply
    rintro (i|i) (j|j) <;>
      simp [framed, rcol, q, P, T, QMat.mul_apply_fintype, star_smul, star_trivial,
        smul_mul_assoc, mul_smul_comm, smul_smul] <;> module
  rw [e]
  exact le_add_of_nonneg_right (add_nonneg (smul_nonneg (by unfold q; positivity)
    (col_positive _)) (smul_nonneg (sq_nonneg _) (col_positive _)))

include hrepeat in
private theorem loss_frame [Finite I] [Finite J] (B : Edges I Packet)
    (D : HMat I) (X : QCol I) (hj : Nat.card J = a) (u t : ℝ) :
    S.loss (B.block 0 0) (framed J D X) (rcol I J u) (t + a * u^2) =
      (S.loss B D (u • X) t + a * u^2 * S.center B D) * a.factorial := by
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have e : S.center ((B.block 0 0).aug 0)
      (hmatAug (framed J D X) (rcol I J u) (t/a + u^2)) =
      S.center ((B.aug 0).block 0 0)
        (framed J (hmatAug D (u • X) (t/a)) (qmatVcat X ((-u) • 1))) := by
    apply S.center_congr ((Equiv.sumAssoc ..).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm))
    · apply Edges.ext
      rintro ((_|_)|_) ((_|_)|_) <;> simp
    · apply HMat.ext_apply
      rintro ((i|⟨⟩)|i) ((j|⟨⟩)|j) <;>
        simp [rcol, framed, hmatAug, -HMat.mat_select, QMat.mul_apply_fintype,
          QMat.diag_apply, QMat.one_apply, pow_two, ← Quaternion.coe_mul_eq_smul]
      all_goals rw [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, add_neg_cancel]
  rw [loss, loss, add_div, mul_div_cancel_left₀ _ ha, e,
    S.center_frame hrepeat _ _ _ hj, S.center_frame hrepeat _ _ _ hj]; ring

private theorem cap_frame [Finite I] [Finite J] {D : HMat I} {x : QCol I} {M b : ℝ}
    (hj : Nat.card J = a) (hD : cap a D ≤ M) (hx : x.cov.tr ≤ b) (u : ℝ) :
    cap a (framed J D (u • x)) ≤ M + a * (u^2 * b + a) - a := by
  rw [cap, framed, trace_block, trace_add, trace_cov_smul,
    trace_onesCol, Nat.card_sum, hj, Nat.cast_add]
  have : cap a D + a * (u^2 * x.cov.tr + a) - a ≤ M + a * (u^2 * b + a) - a := by
    gcongr
  refine le_trans (le_of_eq ?_) this; rw [cap]; ring

private theorem rcol_sum [Fintype I] [Fintype J] (hj : Nat.card J = a) (u : ℝ) :
    (∑ i, ‖rcol I J u i ()‖) ≤ a * |u| := by
  simp [rcol, Fintype.sum_sum_type, norm_smul, ← hj, Nat.card_eq_fintype_card]

include hrepeat
/-- The dimension-uniform finite-loss secant estimate. -/
theorem eventually_secant_le_loss (M b : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {I : Type} [Finite I] (B : Edges I Packet)
      (D : HMat I) (x : QCol I), cap a D ≤ M → x.cov.tr ≤ b →
      S.center B D - S.center B (D - s • x.cov) ≤ s * (S.loss B D x t + ε) := by
  obtain ⟨u, hu, herr⟩ : ∃ u : ℝ, 0 < u ∧ a * u^2 * Real.exp M < ε / 2 := by
    let f (u : ℝ) := a * u^2 * Real.exp M
    have hf : Continuous f := by fun_prop
    have hf0 : f 0 < ε / 2 := by simpa [f] using half_pos hε
    exact ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and
      (hf.continuousWithinAt.eventually (gt_mem_nhds hf0))).exists
  let m := M + a * (u⁻¹^2 * b + a) - a
  have happ := S.sparse m (a * |u|) hs
    (show 0 < s * (ε / 2) * a.factorial by positivity)
  have ht : Tendsto (fun t : ℝ => t + a * u^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by positivity)) tendsto_id
  filter_upwards [ht.eventually happ] with t h
  intro I _ B D x hD hx
  let := Fintype.ofFinite I
  have hj : Nat.card (Fin a) = a := by simp
  let X := u⁻¹ • x
  have he : u • X = x := smul_inv_smul₀ hu.ne' _
  have hz := h (B.block 0 0) (framed (Fin a) D X) (rcol I (Fin a) u)
    (cap_frame hj hD hx _) (rcol_sum hj _)
  have hp := (sub_le_sub_left (S.centerLaw_of_laws.center_mono _
    (frame_le D X u hs.le)) _).trans hz
  rw [S.loss_frame hrepeat _ _ _ hj, S.center_frame hrepeat _ _ _ hj, S.center_frame hrepeat _ _ _ hj,
    he, ← sub_mul, ← mul_assoc s, ← add_mul] at hp
  have hc : a * u^2 * S.center B D ≤ ε / 2 :=
    le_trans (mul_le_mul_of_nonneg_left (S.center_le_of_cap B hD) (by positivity)) herr.le
  refine ((mul_le_mul_iff_left₀ (by positivity)).mp hp).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hc hs.le]

theorem eventually_rate_le_loss (M b : ℝ) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ {I : Type} [Finite I] (B : Edges I Packet)
      (D : HMat I) (x : QCol I), cap a D ≤ M → x.cov.tr ≤ b →
      S.rate B (D - s • x.cov) x ≤ S.loss B D x t + ε := by
  filter_upwards [S.eventually_secant_le_loss hrepeat M b hs hε] with t h
  intro I _ B D x hD hx
  exact (mul_le_mul_iff_right₀ hs).mp ((S.secant_cov_backward B D x hs.le).1.trans
    (h B D x hD hx))

end Raw.Sky

end Conjectures.Bsd.SpineP677.C09

end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C09/Matrix/Leaves, from bounded covariance trace to a uniform single-slot estimate. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Topology Classical
namespace Conjectures.Bsd.SpineP677.C09

open Filter
open scoped Quaternion Topology Classical


open Set Raw

variable {I J K : Type} {a : ℕ} {k s t m : ℝ}

namespace Foam


variable [Finite I] [Finite J]

def dir (J : Type) [Finite J] (x : QCol I) (k m : ℝ) : QCol (I ⊕ J) :=
  qmatVcat x (k • leaf J m)

def state (J : Type) [Finite J] (a : ℕ) (D : HMat I) (x : QCol I)
    (k m s : ℝ) : HMat (I ⊕ J) :=
  foam a D x (leaf J m) k - z k s • (dir J x k m).cov

theorem norm_sq_leaf (hm : 0 ≤ m) (hn : (Nat.card J : ℝ) * m ≤ 1) :
    (leaf J m).cov.tr ≤ 1 := by
  rw [leaf, trace_cov_smul, Real.sq_sqrt hm, trace_onesCol, mul_comm]; exact hn

theorem norm_sq_dir {x : QCol I} {b : ℝ}
    (hx : x.cov.tr ≤ b) (hm : 0 ≤ m) (hn : (Nat.card J : ℝ) * m ≤ 1) :
    (dir J x k m).cov.tr ≤ b + k ^ 2 := by
  rw [dir, trace_vcat, trace_cov_smul]
  exact add_le_add hx (mul_le_of_le_one_right (sq_nonneg _) (norm_sq_leaf hm hn))

theorem cap_state {D : HMat I} {x : QCol I} {M : ℝ} (ha : (a : ℝ) ≠ 0)
    (hD : cap a D ≤ M) (hm : 0 ≤ m) (hn : (Nat.card J : ℝ) * m ≤ 1)
    (hs : 0 ≤ s) (hg : 0 < g k s) :
    cap a (state J a D x k m s) ≤ M + a * |k| := by
  rw [state]
  apply (cap_mono a (sub_le_self _ (smul_nonneg (div_nonneg hs hg.le)
    (col_positive _)))).trans
  rw [foam, cap_block]
  refine add_le_add hD ?_
  rw [cap, trace_add, trace_smul, trace_one, trace_smul,
    mul_add, mul_inv_cancel_left₀ ha, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (le_abs_self k) (trace_nonneg (col_positive _))).trans
      (mul_le_of_le_one_right (abs_nonneg k) (norm_sq_leaf hm hn)))
    (by positivity)

variable (D : HMat I) (x : QCol I)

theorem state_step :
    state J a D x k m t =
      state J a D x k m s - (z k t - z k s) • (dir J x k m).cov := by
  rw [state, state, sub_smul]; abel

theorem state_block (hg : 0 < g k s) :
    state J a D x k m s =
      hmatBlock (D - z k s • x.cov) ((g k s)⁻¹ • (x * (leaf J m).adj))
        ((a : ℝ)⁻¹ • (1 : HMat J) + (k * (g k s)⁻¹) • (leaf J m).cov) := by
  have e : (g k s)⁻¹ = 1 - k * z k s := by
    unfold z; field_simp; unfold g; ring
  rw [state, foam, dir, e]
  apply HMat.ext_apply
  rintro (i|i) (j|j) <;>
    simp [QMat.mul_apply_fintype, star_smul, star_trivial,
      smul_mul_assoc, mul_smul_comm, smul_smul] <;> module

theorem state_equiv [Finite K] (hg : 0 < g k s) (e : K ≃ J) :
    (state J a D x k m s).select (Equiv.sumCongr (Equiv.refl I) e) =
      state K a D x k m s := by
  rw [state_block _ _ hg, state_block _ _ hg]
  apply HMat.ext_apply
  rintro (_|_) (_|_) <;>
    simp [QMat.mul_apply_fintype, leaf, QMat.one_apply, -HMat.mat_select]

set_option maxHeartbeats 600000 in
theorem state_leaf (hg : 0 < g k s) :
    (state (J ⊕ Unit) a D x k m s).select (Equiv.sumAssoc ..) =
      hmatAug (state J a D x k m s) ((√m/g k s) • dir J x k m)
        ((a : ℝ)⁻¹ + k*(√m)^2/g k s) := by
  rw [state_block _ _ hg, state_block _ _ hg]
  apply HMat.ext_apply
  rintro ((i|i)|i) ((j|j)|j) <;>
    simp [dir, hmatAug, -HMat.mat_select, QMat.mul_apply_fintype, leaf, QMat.one_apply,
      QMat.diag_apply, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
      div_eq_mul_inv, pow_two, mul_comm, mul_left_comm, mul_assoc]
  all_goals try simp [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul,
    smul_smul, mul_comm, mul_left_comm, mul_assoc]
  all_goals simp [← Quaternion.coe_mul_eq_smul, mul_assoc]

end Foam

namespace Raw.Sky
open Foam
variable {G : QGroup} (S : Sky G a)

private def front (J : Type) [Finite J] [Finite I] (B : Edges I Packet)
    (D : HMat I) (x : QCol I) (k m s : ℝ) : ℝ :=
  S.center (B.block 0 0) (state J a D x k m s)

variable [S.BaseLaw] [Finite I] [Finite J] [Finite K]
variable (B : Edges I Packet) (D : HMat I) (x : QCol I)

private theorem front_congr (hg : 0 < g k s) (h : Nat.card J = Nat.card K) :
    S.front J B D x k m s = S.front K B D x k m s := by
  obtain ⟨e⟩ := Finite.card_eq.mp h.symm
  apply S.center_congr _ _ (state_equiv _ _ hg e)
  apply Edges.ext; rintro (_|_) (_|_) <;> simp

private theorem front_empty [IsEmpty J] (hg : 0 < g k s) :
    S.front J B D x k m s = S.center B (D - z k s • x.cov) := by
  have ez : (g k s)⁻¹ • (x * (leaf J m).adj) = 0 := by
    apply QMat.ext
    intro _ j
    exact isEmptyElim j
  rw [front, state_block _ _ hg, ez, S.center_block, S.center_isEmpty (ι := J), mul_one]

private theorem center_aug_loss {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    S.center (B.aug 0) (hmatAug D (v • x) (v^2 * (t/a))) =
      v^2 * t * S.center B D - v^2 * S.loss B D x t := by
  have h : HMat.diag (fun _ : Unit => v^2 * (t/a)) =
      v^2 • HMat.diag (fun _ : Unit => t/a) := by
    apply HMat.ext_apply
    intro i j
    simp [QMat.diag_apply, ← Quaternion.coe_mul_eq_smul]
  rw [hmatAug, h]
  change S.center (B.block 0 0) _ = _
  rw [S.center_block_scale _ _ _ _ hv, Nat.card_unique, pow_one, loss]
  rw [mul_sub, ← mul_assoc, sub_sub_cancel]
  rfl

private theorem front_leaf (hg : 0 < g k s) (hm : 0 < m)
    (h : Nat.card K = Nat.card J + 1) :
    S.front K B D x k m s = (1 + a*k*m/g k s)* S.front J B D x k m s -
      m/(g k s)^2 * S.loss (B.block 0 0) (state J a D x k m s)
        (dir J x k m) (slot a k s m) := by
  have hc : Nat.card K = Nat.card (J ⊕ Unit) := by simp [Nat.card_sum, h]
  let v := √m / g k s
  have hv : 0 ≤ v := by unfold v; positivity
  have hv2 : v^2 = m/(g k s)^2 := by unfold v; rw [div_pow, Real.sq_sqrt hm.le]
  have ht : v^2 * slot a k s m = 1 + a*k*m/g k s := by
    rw [hv2, slot]; field_simp
  rw [S.front_congr B D x hg hc, front, front, ← hv2, ← ht,
    ← S.center_aug_loss _ _ _ hv]
  apply S.center_congr (Equiv.sumAssoc ..)
  · apply Edges.ext
    rintro ((_|_)|_) ((_|_)|_) <;> simp
  · rw [state_leaf _ _ hg, ← mul_div_assoc, ht, Real.sq_sqrt hm.le]
    have ha : (a : ℝ) ≠ 0 := by exact_mod_cast S.pos.ne'
    congr 1; field_simp

private def frontRate (J : Type) [Finite J] (k m s : ℝ) : ℝ :=
  S.rate (B.block 0 0) (state J a D x k m s) (dir J x k m)

private theorem front_sec (hs : 0 < g k s) (ht : 0 < g k t) (hst : s < t) (m : ℝ) :
    ∃ r ∈ Icc (S.frontRate B D x J k m t) (S.frontRate B D x J k m s),
      S.front J B D x k m s - S.front J B D x k m t = (z k t - z k s) * r := by
  have hp : 0 < z k t - z k s := by
    rw [z_sub hs ht]
    exact div_pos (sub_pos.mpr hst) (mul_pos hs ht)
  have e := S.secant_cov_backward (B.block 0 0)
    (state J a D x k m s) (dir J x k m) hp.le
  rw [← state_step] at e
  exact ⟨_, ⟨(le_div_iff₀' hp).mpr e.1, (div_le_iff₀' hp).mpr e.2⟩,
    (mul_div_cancel₀ _ hp.ne').symm⟩

variable (hrepeat : ∀ {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : HMat (J ⊕ K))
      (f : L → J) (hf : ∀ j, fiberSize f j = a),
    S.center (Edges.block (0 : Edges L Packet) B 0)
      (hmatSelect (I := L ⊕ K) (J := J ⊕ K) (Sum.map f id) D) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D)

include hrepeat
private theorem eventually_leaves_pos (M b : ℝ) {ε d : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {I J : Type} [Finite I] [Finite J]
      (B : Edges I Packet) (D : HMat I) (x : QCol I),
      Nat.card J = n → cap a D ≤ M → x.cov.tr ≤ b →
      dist (S.center (B.block 0 0) (foam a D x (leaf J (n : ℝ)⁻¹) (d-1)))
        (d ^ a * S.center B (D - d⁻¹ • x.cov)) < ε := by
  let k := d - 1
  have g1 : g k 1 = d := by unfold g k; ring
  have z1 : z k 1 = d⁻¹ := by rw [z, g1, one_div]
  obtain ⟨L, hL, hg⟩ := exists_interval (show 0 < 1 + k by unfold k; linarith)
  let M' := M + a * |k|
  let b' := b + k ^ 2
  let U := max (Real.exp M') (Real.exp 1 * a * b' * Real.exp M')
  obtain ⟨h, η, δ, hh, hη, hδ, htransport⟩ := transport a U he hL hg
  obtain ⟨τ, hτ, hz⟩ := z_step hg hh
  obtain ⟨T, hT⟩ := eventually_atTop.mp (S.eventually_rate_le_loss hrepeat M' b' hτ hη)
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have htend : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  filter_upwards [slot_ge a hg (max 0 T), htend.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with n hslot hmδ hn
  intro I J _ _ B D x hJ hD hx
  let m := (n : ℝ)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hnm : n * m = 1 := mul_inv_cancel₀ (by positivity)
  let V (j : ℕ) := S.front (Fin j) B D x k m
  let R (j : ℕ) := S.frontRate B D x (Fin j) k m
  have V0 : V 0 1 = S.center B (D - d⁻¹ • x.cov) := by
    unfold V; rw [S.front_empty _ _ _ (g1.symm ▸ hd), z1]
  have Vn : V n 0 =
      S.center (B.block 0 0) (foam a D x (leaf J m) (d-1)) := by
    have hcard : Nat.card (Fin n) = Nat.card J := by simp [hJ]
    unfold V
    rw [S.front_congr _ _ _ (show 0 < g k 0 by simp [g]) hcard,
      front, state, z, zero_div, zero_smul, sub_zero]
  have hjm {j} (hj : j ≤ n) : (Nat.card (Fin j) : ℝ) * m ≤ 1 := by
    rw [Nat.card_fin, ← hnm]; gcongr
  have hcap {j s} (hj : j ≤ n) (hs : s ∈ Icc 0 L) :
      cap a (state (Fin j) a D x k m s) ≤ M' :=
    cap_state ha hD hm.le (hjm hj) hs.1 (hg _ hs)
  have hdir {j} (hj : j ≤ n) : (dir (Fin j) x k m).cov.tr ≤ b' :=
    norm_sq_dir hx hm.le (hjm hj)
  rw [dist_comm, ← Vn, ← V0, ← g1]
  apply htransport n m V R hm hmδ hnm
  · intro j hj s hs
    refine ⟨⟨S.center_nonneg .., (S.center_le_of_cap _ (hcap hj hs)).trans
      (le_max_left ..)⟩, S.centerLaw_of_laws.rate_nonneg .., ?_⟩
    unfold R frontRate
    refine (S.centerLaw_of_laws.rate_le ..).trans (le_trans ?_ (le_max_right ..))
    rw [← trace_col]
    apply (mul_le_mul_of_nonneg_left (budget_le (hcap hj hs))
      (mul_nonneg (by positivity) (trace_nonneg (col_positive _)))).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdir hj) (by positivity))
      (Real.exp_pos _).le
  · intro j _ s hs t ht hst
    exact S.front_sec _ _ _ (hg _ hs) (hg _ ht) hst _
  · intro j hj s hs hsh
    have e := S.front_leaf B D x (hg _ hs) hm
      (show Nat.card (Fin (j+1)) = Nat.card (Fin j) + 1 by simp)
    have h0 := max_le_iff.mp (hslot s hs)
    refine ⟨_, ⟨?_, S.centerLaw_of_laws.loss_le_rate _ _ _ h0.1⟩, e⟩
    unfold R frontRate
    rw [sub_le_iff_le_add]
    refine le_trans ?_ (hT _ h0.2 _ _ _ (hcap hj.le hs) (hdir hj.le))
    apply S.centerLaw_of_laws.rate_mono
    rw [state_step (s := s)]
    apply sub_le_sub_left
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr (hz s hs hsh)) (col_positive _)

private theorem eventually_leaves (M b d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {I J : Type} [Finite I] [Finite J]
      (B : Edges I Packet) (D : HMat I) (x : QCol I),
      Nat.card J = n → cap a D ≤ M → x.cov.tr ≤ b →
      dist (S.center (B.block 0 0) (foam a D x (leaf J (n : ℝ)⁻¹) (d-1)))
        (max d 0 ^ a * S.center B (D - d⁻¹ • x.cov)) < ε := by
  rcases lt_or_ge 0 d with hd | hd
  · simp only [max_eq_left hd.le]
    exact S.eventually_leaves_pos hrepeat M b hd he
  have ha := S.pos.ne'
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u^a * Real.exp M < ε/2 := by
    have hc : Continuous (fun u : ℝ => u^a * Real.exp M) := by fun_prop
    exact hc.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [zero_pow ha] using half_pos he))
  obtain ⟨u, hu', hu⟩ := (hsmall.and
    (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin)).exists
  filter_upwards [S.eventually_leaves_pos hrepeat M b hu (half_pos he)] with n h
  intro I J _ _ B D x hJ hD hx
  let y := leaf J (n : ℝ)⁻¹
  rw [max_eq_right hd, zero_pow ha, zero_mul, Real.dist_eq, sub_zero,
    abs_of_nonneg (S.center_nonneg ..)]
  have hfoam : foam a D x y (d-1) ≤ foam a D x y (u-1) := by
    have e : foam a D x y (u-1) - foam a D x y (d-1) =
        (u-d) • (qmatVcat (0 : QCol I) y).cov := by
      apply HMat.ext_apply
      rintro (i|i) (j|j) <;>
        simp [foam, QMat.mul_apply_fintype] <;> module
    rw [← sub_nonneg, e]
    exact smul_nonneg (sub_nonneg.mpr (hd.trans hu.le)) (col_positive _)
  apply lt_of_le_of_lt (S.centerLaw_of_laws.center_mono _ hfoam)
  have hbound : u ^ a * S.center B (D - u⁻¹ • x.cov) < ε/2 := by
    apply lt_of_le_of_lt _ hu'
    exact mul_le_mul_of_nonneg_left (S.center_le_of_cap _
      ((cap_mono a (sub_le_self _ (smul_nonneg (by positivity) (col_positive x)))).trans hD))
      (by positivity)
  specialize h B D x hJ hD hx
  rw [Real.dist_eq, abs_lt] at h
  linarith only [h.2, hbound]

omit hrepeat in
private theorem leaves_zero (y : QCol J) :
    S.center (B.block 0 0) (foam a D 0 y 0) = S.center B D := by
  let := Fintype.ofFinite J
  have hd : wdiag a (fun _ : J => 1) = (a : ℝ)⁻¹ • (1 : HMat J) := by
    apply HMat.ext_apply
    intro i j
    by_cases e : i = j <;>
      simp [wdiag_apply, QMat.one_apply, e, ← Quaternion.coe_mul_eq_smul]
  have hc : S.center 0 ((a : ℝ)⁻¹ • (1 : HMat J)) = 1 := by
    rw [← hd, S.center_wdiag_zero]
    simp
  simpa [foam] using (S.center_block B 0 D ((a : ℝ)⁻¹ • (1 : HMat J))).trans
    (by rw [hc, mul_one])

/-- Spread one pivot; uniform on sets of bounded budget for the base matrix
and bounded norm for the coupling vector. -/
theorem leaves_of_repeat (M b d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ {I J : Type} [Finite I] [Finite J]
      (B : Edges I Packet) (D : HMat I) (x : QCol I),
      ((d = 1 ∧ x = 0) ∨ m ≤ Nat.card J) →
      cap a D ≤ M → x.cov.tr ≤ b →
      dist (S.center (B.block 0 0)
        (foam a D x (leaf J (Nat.card J : ℝ)⁻¹) (d-1)))
        (max d 0 ^ a * S.center B (D - d⁻¹ • x.cov)) < ε := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (S.eventually_leaves hrepeat M b d he)
  refine ⟨m, ?_⟩
  intro I J _ _ B D x h hD hx
  rcases h with ⟨rfl, rfl⟩ | h
  · rw [sub_self, S.leaves_zero]
    simpa
  exact hm _ h B D x rfl hD hx


theorem matrixLaw_of_repeat : S.MatrixLaw :=
  S.matrixLaw_of_repeat_leaves hrepeat (S.leaves_of_repeat hrepeat)

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09
end

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   C09/Matrix/Pivot. One group of repeated indices. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Conjectures.Bsd.SpineP677.C10 (qmatVcat)
open Filter
open scoped Topology Classical

namespace Conjectures.Bsd.SpineP677.C09
open Raw
namespace Raw.Sky
variable {G : QGroup} {a : ℕ}
variable (S : Sky G a) [S.BaseLaw]
variable {I J : Type} [Finite I] [Finite J]
private theorem rate_internal (D D' : HMat (I ⊕ J)) (B : Edges I Packet)
    (d : I → ℝ) (hd : B.fee ≤ d) (he : D' = D + wdiag a (Sum.elim d 0))
    (x : QCol (I ⊕ J)) {b : ℝ} (hb : 0 ≤ b)
    (hz : S.center 0 (hmatAug (hmatLr D) (QMat.select (Sum.inr : J → I ⊕ J) * x) (b/a)) = 0)
    (hw : ∀ i, 0 < widths a D' i)
    (hp : 0 ≤ hmatAug D' x (b/a)) :
    S.rate (B.block 0 0) D x = b * S.center (B.block 0 0) D := by
  have hz' : S.center ((B.block 0 0).aug 0) (hmatAug D x (b/a)) = 0 := by
    apply S.center_eq_zero_of_select
      ((Sum.inr_injective (α := I) (β := J)).sumMap (Function.injective_id (α := Unit)))
    convert hz using 2
    · apply Edges.ext; rintro (_|_) (_|_) <;> rfl
    apply HMat.ext_apply
    rintro (i|⟨⟩) (j|⟨⟩) <;> simp [hmatAug, hmatLr, hmatSelect, -HMat.mat_select]
    all_goals first | exact entry_pick Sum.inr x _ | exact (entry_pick Sum.inr x _).symm |
      exact congrArg star (entry_pick Sum.inr x _) | exact congrArg star (entry_pick Sum.inr x _).symm
  refine le_antisymm ?_ ?_
  · have hz'' : S.center 0 (hmatAug (hmatLr D') (QMat.select (Sum.inr : J → I ⊕ J) * x) (b/a)) = 0 := by

      have hl : hmatLr D' = hmatLr D := by
        rw [he, wdiag_block, wdiag_zero]
        apply HMat.ext_apply; intros; simp [hmatLr, hmatSelect, -HMat.mat_select]
      rw [hl]; exact hz
    apply le_of_tendsto (S.centerLaw_of_laws.tendsto_loss _ _ _)
    filter_upwards [eventually_ge_atTop b] with t ht
    have g := S.centerLaw_of_laws.center_internal D' hw B d hd x hb ht hz''
    dsimp only at g
    rw [show D' - wdiag a (Sum.elim d 0) = D by rw [he, add_sub_cancel_right]] at g
    have s := S.sat_nonneg hp (.inr ())
    have slope := S.sat_iff.mp s (t-b) (sub_nonneg.mpr ht)
    rw [aug_add_wdiag_inr, ← add_div, add_sub_cancel, ← Edges.aug_zero,
      S.without_aug_inr, Edges.aug_zero] at slope
    rw [loss]
    linarith only [g, slope, S.center_nonneg 0 (hmatAug D' x (b/a))]
  · simpa [loss, hz'] using S.centerLaw_of_laws.loss_le_rate (B.block 0 0) D x hb

include S in
private theorem exists_diagonal_majorant (D : HMat I) (f : I → ℝ) :
    ∃ d, f ≤ d ∧ (D + wdiag a d).PosDef := by

  obtain ⟨r, hr⟩ := Finite.exists_le (fun i => f i / a)
  obtain ⟨v,hv,hpd⟩ := pd_margin (finite_one_pos I) (-D)
  have hp := pd_smul hpd (inv_pos.mpr hv)
  rw [smul_neg, sub_neg_eq_add, smul_add, inv_smul_smul₀ hv.ne', add_comm] at hp
  let t := max r v⁻¹
  have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
  refine ⟨fun _ => t * a, fun i => (div_le_iff₀ ha).mp ((hr i).trans (le_max_left ..)), ?_⟩
  have eq : wdiag a (fun _ : I => t * a) = t • (1 : HMat I) := by
    apply HMat.ext_apply; intro i j
    by_cases h : i = j <;>
      simp [wdiag_apply, QMat.one_apply, h, mul_div_cancel_right₀ _ ha.ne',
        ← Quaternion.coe_mul_eq_smul]
  rw [eq]
  exact pd_of_le hp (add_le_add le_rfl
    (scalar_order (le_max_right ..) (finite_one_pos I).nonneg))

private def tailCol (x : QCol (I ⊕ J)) : QCol J := QMat.select (Sum.inr : J → I ⊕ J) * x
private def headCol (x : QCol (I ⊕ J)) : QCol I := QMat.select (Sum.inl : I → I ⊕ J) * x

@[simp] private lemma tailCol_apply (x : QCol (I ⊕ J)) (j : J) (u : Unit) :
    tailCol x j u = x (.inr j) u := entry_pick Sum.inr x j

@[simp] private lemma headCol_apply (x : QCol (I ⊕ J)) (i : I) (u : Unit) :
    headCol x i u = x (.inl i) u := entry_pick Sum.inl x i

set_option maxHeartbeats 550000 in
theorem rate_pivot (D : HMat I) (B : Edges I Packet)
    (x : QCol (I ⊕ J)) (hx : tailCol x = onesCol J)
    (hj : Nat.card J = a) {u : ℝ} (hu : 0 < u) :
    S.rate (B.block 0 0) (hmatBlock D 0 0 + u • x.cov) x =
      (a * u⁻¹) * S.center (B.block 0 0) (hmatBlock D 0 0 + u • x.cov) := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
  obtain ⟨d, hd, hp⟩ := S.exists_diagonal_majorant D B.fee
  let D' := D + wdiag a d
  have lr (A : HMat I) : hmatLr (hmatBlock A 0 0 + u • x.cov) = u • (tailCol x).cov := by
    apply HMat.ext_apply; intros
    simp [hmatLr, hmatSelect, -HMat.mat_select, QMat.mul_apply_fintype]
  have hblock : 0 ≤ hmatBlock D' 0 (0 : HMat J) := by
    let := Fintype.ofFinite I
    let L := QMat.select (Sum.inl : I → I ⊕ J)
    have ee : hmatBlock D' 0 (0 : HMat J) = D'.pull L := by
      apply HMat.ext_apply; rintro (i|i) (j|j) <;>
        simp [L, QMat.mul_apply_fintype, QMat.select_apply, apply_ite star, ite_mul, mul_ite]
    rw [ee]
    apply HMat.nonneg_iff.mpr
    intro z
    simpa [D', HMat.quad, QMat.mul_assoc] using HMat.quad_nonneg hp.nonneg (L * z)
  refine S.rate_internal _ (hmatBlock D' 0 0 + u • x.cov) B d hd ?_ x (by positivity) ?_ ?_ ?_
  · rw [wdiag_block, wdiag_zero, add_right_comm (hmatBlock D _ _)]
    congr 1
    apply HMat.ext_apply
    rintro (i|i) (j|j) <;> simp [D']
  · rw [lr, mul_div_cancel_left₀ _ ha.ne']
    change S.center 0 (hmatAug (u • (tailCol x).cov) (tailCol x) u⁻¹) = 0
    rw [S.center_aug_cov _ hu, hj, sub_self, zero_mul, zero_mul]
  · rintro (i|j)
    · rw [widths_add, widths_block, Pi.add_apply]
      exact add_pos_of_pos_of_nonneg (S.widths_pos_of_pd hp i)
        (mul_nonneg ha.le (pivot_nonneg (smul_nonneg hu.le (col_positive x)) _))
    · have eq : widths a (hmatBlock D' 0 0 + u • x.cov) (.inr j) =
          widths a (hmatLr (hmatBlock D' 0 0 + u • x.cov)) j := by
        simp [widths_apply, HMat.diagonal, hmatLr, hmatSelect, -HMat.mat_select]
      rw [eq, lr, hx]
      simpa [widths_apply, HMat.diagonal, QMat.mul_apply_fintype] using mul_pos ha hu
  · rw [mul_div_cancel_left₀ _ ha.ne']
    exact (aug_cov_nonneg x hu).trans (aug_mono (le_add_of_nonneg_left hblock) x _)



set_option maxHeartbeats 600000 in
theorem center_pivot (D : HMat I) (B : Edges I Packet)
    (x : QCol (I ⊕ J)) (hx : tailCol x = onesCol J)
    (hj : Nat.card J = a) {u : ℝ} (hu : 0 ≤ u) :
    S.center (B.block 0 0) (hmatBlock D 0 0 + u • x.cov) =
      u ^ a * (S.center B D * a.factorial) := by
  let F (t : ℝ) := S.center (B.block 0 0)
    (hmatBlock (D + t • (headCol x).cov)
      (√t • (headCol x * (tailCol x).adj)) (tailCol x).cov)
  let V (t : ℝ) := S.center (B.block 0 0) (hmatBlock D 0 0 + t • x.cov)
  have cont : Continuous F := by
    apply (S.continuous_center _).comp
    apply continuous_iff_continuousAt.mpr
    intro t
    apply tendsto_entries.mpr
    rintro (i|i) (j|j) <;>
      simp only [entry_block_ll, entry_block_lr, entry_block_rl, entry_block_rr]
    · exact tendsto_entries.mp ((continuous_const (y := D) |>.add
        (continuous_id'.smul (continuous_const (y := (headCol x).cov)))).tendsto t) i j
    · exact (Real.continuous_sqrt.tendsto t).smul
        (tendsto_const_nhds (x := (headCol x * (tailCol x).adj) i j))
    · exact ((Real.continuous_sqrt.tendsto t).smul
        (tendsto_const_nhds (x := (headCol x * (tailCol x).adj) j i))).star
    · exact tendsto_const_nhds
  have e (t : ℝ) (ht : 0 ≤ t) : V t = t ^ a * F t := by
    have eq := S.center_block_scale (D + t • (headCol x).cov) (√t • (headCol x * (tailCol x).adj))
      (tailCol x).cov B (Real.sqrt_nonneg t)
    rw [smul_smul, ← pow_two, Real.sq_sqrt ht, hj] at eq
    unfold V F
    rw [← eq]
    congr 1
    apply HMat.ext_apply
    rintro (i|i) (j|j) <;> simp [QMat.mul_apply_fintype, star_smul, star_trivial]
  have e' (t : ℝ) (ht : 0 < t) : F t = V t / t ^ a := by
    rw [e _ ht.le, mul_div_cancel_left₀ _ (by positivity)]
  have fzero : F 0 = S.center B D * a.factorial := by
    unfold F
    rw [zero_smul, add_zero, Real.sqrt_zero, zero_smul, S.center_block,
      hx, S.center_onesCol _ hj.le, hj, Nat.descFactorial_self]
  rw [← fzero, ← eq_of_deriv_left_zero hu cont.continuousOn _, ← e _ hu]
  intro t ht
  have hd : HasDerivWithinAt V ((a * t⁻¹) * V t) (Set.Iic t) t := by
    unfold V
    rw [← S.rate_pivot _ _ _ hx hj ht.1]
    exact S.centerLaw_of_laws.deriv_center ..
  have pt : t^a ≠ 0 := pow_ne_zero _ ht.1.ne'
  have te : (a * t⁻¹) * V t * t^a - V t * (a * t^(a-1)) = 0 := by
    have e1 : t^(a-1) = t^a * t⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff ht.1.ne', ← pow_succ,
        Nat.sub_add_cancel (S.pos)]
    rw [e1]; ring
  have hdiv := hd.div (hasDerivAt_pow a t).hasDerivWithinAt pt
  rw [te, zero_div] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_ (e' _ ht.1)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with v hv using e' v hv


theorem center_replicated (D : HMat I) (B : Edges I Packet)
    (x : QCol I) {d : ℝ} (hd : 0 < d) (hj : Nat.card J = a) :
    S.center (B.block 0 0) (hmatBlock D (x * (onesCol J).adj) (d • (onesCol J).cov)) =
      d ^ a * (S.center B (D - d⁻¹ • x.cov) * a.factorial) := by
  have e : hmatBlock D (x * (onesCol J).adj) (d • (onesCol J).cov) =
      hmatBlock (D - d⁻¹ • x.cov) 0 0 + d • (qmatVcat (d⁻¹ • x) (onesCol J)).cov := by
    apply HMat.ext_apply
    rintro (i|i) (j|j) <;>
      simp [QMat.mul_apply_fintype, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← mul_assoc, mul_inv_cancel₀ hd.ne', smul_inv_smul₀ hd.ne']
  rw [e, S.center_pivot _ _ _ _ hj hd.le]
  apply QMat.ext; intro i j; rw [tailCol_apply]; rfl

open Elimination

theorem center_repeat_one (B : Edges I Packet)
    (D : HMat (Unit ⊕ I)) (hj : Nat.card J = a) :
    S.center (Edges.block 0 B 0)
        (D.select (Sum.map (fun _ : J => ()) id)) =
      a.factorial * ((hmatUl D).detP ^ a * S.center B (reduce D)) := by
  let d := (hmatUl D).diagonal ()
  let R := D.select (Sum.map (fun _ : J => ()) id)
  have e : hmatUl D = d • (1 : HMat Unit) := by
    apply HMat.ext_apply; rintro ⟨⟩ ⟨⟩
    simp [QMat.one_apply, ← Quaternion.coe_mul_eq_smul, d]
  rw [e, clipped_scalar]
  by_cases hd : 0 < d
  · have he : S.center (Edges.block 0 B 0) R =
        S.center (B.block 0 0)
          (hmatBlock (hmatLr D) ((hmatUr D).adj * (onesCol J).adj) (d • (onesCol J).cov)) := by
      apply S.center_congr (Equiv.sumComm _ _)
      · apply Edges.ext
        rintro (_|_) (_|_) <;> simp
      · apply HMat.ext_apply
        rintro (i|i) (j|j) <;>
          simp [R, d, hmatLr, hmatUr, hmatUl, hmatSelect, -HMat.mat_select,
            HMat.star_apply, QMat.mul_apply_fintype, ← Quaternion.coe_mul_eq_smul]
    rw [he, S.center_replicated _ _ _ hd hj, max_eq_left hd.le, reduce, e, scalar_schur hd.ne']
    ring
  · rw [max_eq_right (not_lt.mp hd), zero_pow S.pos.ne', zero_mul, mul_zero]
    obtain ⟨j⟩ : Nonempty J := Finite.card_pos_iff.mp (hj.symm ▸ S.pos)
    apply S.center_eq_zero (i := .inl j)
    rw [widths_select]
    have h := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) a) (not_lt.mp hd)
    simpa [d, hmatUl, hmatSelect, widths_apply, HMat.diagonal, -HMat.mat_select] using h


variable {K L : Type} [Finite K] [Finite L]

private theorem center_lower_bounds (B : Edges K Packet) {D E : HMat K}
    (h : ∀ T, T ≤ D ↔ T ≤ E) : S.center B D = S.center B E :=
  le_antisymm (S.centerLaw_of_laws.center_mono _ ((h D).mp le_rfl))
    (S.centerLaw_of_laws.center_mono _ ((h E).mpr le_rfl))

private theorem spread_reduce (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    S.spreadVol B D = (hmatUl D).detP ^ a * S.center B (reduce D) := rfl

private theorem spread_equiv_top (B : Edges K Packet) (D : HMat (J ⊕ K)) (f : I ≃ J) :
    S.spreadVol B (D.select (Sum.map f id)) = S.spreadVol B D := by
  rw [spread_reduce, spread_reduce, upper_reindex, detP_select]
  by_cases h : (hmatUl D).PosDef
  · rw [S.center_lower_bounds B (bound_reindex h f)]
  rw [HMat.detP_of_not_posDef h, zero_pow S.pos.ne', zero_mul, zero_mul]

theorem spreadVol_assoc (B : Edges K Packet) (D : HMat (I ⊕ J ⊕ K)) :
    S.spreadVol B (D.select (Equiv.sumAssoc ..)) =
      (hmatUl D).detP ^ a * S.spreadVol B (reduce D) := by
  rw [spread_reduce, spread_reduce, ← mul_assoc, ← mul_pow, ← detP_assoc]
  by_cases h : (hmatUl (D.select (Equiv.sumAssoc ..))).PosDef
  · rw [S.center_lower_bounds B (bound_assoc h)]
  rw [HMat.detP_of_not_posDef h, zero_pow S.pos.ne', zero_mul, zero_mul]

theorem spreadVol_one (B : Edges K Packet) (D : HMat (J ⊕ K)) (j : J) :
    S.spreadVol B D =
      (hmatUl (D.select (oneEquiv K j))).detP ^ a *
      S.spreadVol B (reduce (D.select (oneEquiv K j))) := by
  rw [← S.spreadVol_assoc, ← S.spread_equiv_top B D (firstEquiv j)]
  congr 1
  apply HMat.ext_apply
  rintro ((i|i)|i) ((k|k)|k) <;> simp only [entry_select, oneEquiv] <;> rfl

set_option maxHeartbeats 650000 in
theorem center_repeat_eq (B : Edges K Packet) (D : HMat (J ⊕ K))
    (f : L → J) (hf : ∀ j, fiberSize f j = a) :
    S.center (Edges.block 0 B 0) (D.select (Sum.map f id)) =
      (a.factorial : ℝ) ^ Nat.card J * S.spreadVol B D := by
  induction hcard : Nat.card J generalizing J L with
  | zero =>
    have : IsEmpty J := Finite.card_eq_zero_iff.mp hcard
    have : IsEmpty L := Function.isEmpty f
    rw [spread_reduce, detP_empty, reduce_empty, one_pow, one_mul, pow_zero, one_mul]
    apply S.center_congr (Equiv.emptySum L K).symm
    · rfl
    · apply HMat.ext_apply
      intro i j
      simp only [entry_select, hmatLr, hmatSelect]
      rfl
  | succ n ih =>
    obtain ⟨j⟩ : Nonempty J := Finite.card_pos_iff.mp (by omega)
    rw [S.center_fiber _ _ f j, S.spreadVol_one _ _ j]
    let D' := D.select (oneEquiv K j)
    let g := Sum.map (cutFiber f j) (id : K → K)
    have e : (D.select (Sum.map f id)).select (fiberEquiv K f j) =
        (D'.select (Sum.map id g)).select (Sum.map (fun _ => ()) id) := by
      have eh : (Sum.map f (id : K → K)) ∘ (fiberEquiv K f j) =
          oneEquiv K j ∘ (Sum.map id g) ∘ Sum.map (fun _ => ()) id := by
        funext x
        rcases x with x|x|x
        · exact congrArg Sum.inl x.2
        · rfl
        · rfl
      apply HMat.ext_apply
      intro i k
      simp only [entry_select, D']
      exact congrArg₂ (fun x y => D x y) (congrFun eh i) (congrFun eh k)
    have hc : Nat.card {i // i ≠ j} = n := by have := card_cut j; omega
    have ul : hmatUl (D'.select (Sum.map id g)) = hmatUl D' := by
      apply HMat.ext_apply; intros; simp [hmatUl, hmatSelect, -HMat.mat_select]
    rw [e, S.center_repeat_one _ _ (hf j), reduce_map, ul]
    unfold g D'
    rw [ih _ _ (by intro; rw [fiberSize_cutFiber, hf]) hc, pow_succ]
    ring

end Raw.Sky

namespace Raw.Sky

theorem matrixLaw_of_laws {G : QGroup} {a : ℕ} (S : Sky G a) [S.Laws] :
    S.MatrixLaw := by
  letI := S.base
  exact S.matrixLaw_of_repeat (fun B D f hf => S.center_repeat_eq B D f hf)

end Raw.Sky
end Conjectures.Bsd.SpineP677.C09

namespace Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 (EvalTheory)
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Conjectures.Bsd.RadcomC08Spine (Rotor HasTapes price)
open Conjectures.Bsd.LowerWaveFV1 (PacketBound)
open SpineP677

/-- Once the directed sky and actual finite kits have been realized on the
same rotor, the matrix law, secants and limiting calibration follow. -/
theorem roomTask_of_actual_laws
    (provide : ∀ [EvalTheory] [UPTheory]
        {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [Monster W] [W.Scaled] [W.TorComplete]
        {G : QGroup}, G.Full → ∀ (R : Rotor W G) [R.Law] [HasTapes R]
        {a : ℕ}, 0 < a → PacketBound a (price R).cost →
          ∃ r : C10.Room W G a, r.Φ = R.action ∧ r.Actual ∧ r.sky.Laws) :
    SpineP677.RoomTask := by
  apply roomTask_of_actual
  intro ev up W _ _ _ _ _ _ G hG R _ _ a ha hp
  obtain ⟨r, eq, actual, laws⟩ := provide hG R ha hp
  letI := laws
  exact ⟨r, eq, actual, r.sky.matrixLaw_of_laws⟩

end Conjectures.Bsd.RankLowerIndependentRational.S3RoomFixed
end
