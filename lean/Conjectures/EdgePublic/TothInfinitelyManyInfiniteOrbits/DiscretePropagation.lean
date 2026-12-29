import Mathlib
import Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits.DiscreteExposureBase

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscretePropagation

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: Torus Dirichlet Form, Bell-Free Slices, and Algebraic Slice Dissipation -/

/-- The punctured torus Dirichlet form on `Tor d L \ B`. -/
def dirForm (B : Finset (Tor d L)) (v : Tor d L → ℝ) : ℝ :=
  ∑ e : TorEdge d L, if e.1 ∉ B ∧ torTip e ∉ B then (v (torTip e) - v e.1) ^ 2 else 0

lemma dirForm_nonneg (B : Finset (Tor d L)) (v : Tor d L → ℝ) :
    0 ≤ dirForm d L B v :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Slice `k` is bell-free under `ω` if no edge switch in slice `k` fires. -/
def isBellFreeSlice (_hd : 0 < d) (ω : Cfg d L K) (k : ℕ) : Prop :=
  ∀ (j : Fin (nE d L)) (h : k * nE d L + j.val < nS d L K), ω.1 ⟨k * nE d L + j.val, h⟩ = false

private lemma sum_range_sub (f : ℕ → ℝ) (N : ℕ) :
    f 0 - f N = ∑ k ∈ Finset.range N, (f k - f (k + 1)) := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma sum_range_sub_rev (f : ℕ → ℝ) (N : ℕ) :
    f N - f 0 = ∑ k ∈ Finset.range N, (f (k + 1) - f k) := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

lemma blockedAt_succ_of_false (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (ℓ : Fin (nS d L K)) (hf : ω.1 ℓ = false) :
    blockedAt d L K hd T ω ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ =
      blockedAt d L K hd T ω ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ := by
  ext v
  have h1 := blockedAt_succ_iff d L K hd hL T ω ℓ v
  unfold layerSwap at h1
  simp only [hf, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.coe_one, id_eq] at h1
  exact h1

lemma blockedAt_eq_blockedSlice_of_bellFree (hd : 0 < d) (hL : 2 ≤ L) (T : Finset (Tor d L))
    (ω : Cfg d L K) (k : Fin K) (hbf : isBellFreeSlice d L K hd ω k.val)
    (j : ℕ) (hj : j ≤ nE d L) :
    blockedAt d L K hd T ω ⟨k.val * nE d L + j, by
      have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd]⟩ =
    blockedSlice d L K hd T ω k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlt : k.val * nE d L + j < nS d L K := by
      have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd]
    have hstep := blockedAt_succ_of_false d L K hd hL T ω ⟨k.val * nE d L + j, hlt⟩
      (hbf ⟨j, by omega⟩ hlt)
    exact hstep.trans (ih (Nat.le_of_succ_le hj))

lemma swapMat_mulVec (e : TorEdge d L) (v : Tor d L → ℝ) (x : Tor d L) :
    (swapMat d L e).mulVec v x = v (Equiv.swap e.1 (torTip e) x) := by
  simp only [Matrix.mulVec, dotProduct, swapMat]
  rw [Finset.sum_eq_single (Equiv.swap e.1 (torTip e) x)]
  · simp
  · intro y _ hne
    have hne' : Equiv.swap e.1 (torTip e) y ≠ x := fun h => hne (by rw [← h, Equiv.swap_apply_self])
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma layerMat_mulVec_of_unexposed (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) (hnot : ¬ isExposedEdge d L K hd T ω₀ ℓ) (v : Tor d L → ℝ) (x : Tor d L) :
    (layerMat d L K hd pE T ω₀ ℓ).mulVec v x =
      (1 - pE) * v x + pE * v (Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) x) := by
  unfold layerMat
  simp only [hnot, ↓reduceIte, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, swapMat_mulVec]

lemma layerMat_mulVec_of_exposed_false (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) (hexp : isExposedEdge d L K hd T ω₀ ℓ) (hf : ω₀.1 ℓ = false)
    (v : Tor d L → ℝ) :
    (layerMat d L K hd pE T ω₀ ℓ).mulVec v = v := by
  funext x
  unfold layerMat
  simp [hexp, hf]

lemma layerMat_mulVec_of_exposed_true (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) (hexp : isExposedEdge d L K hd T ω₀ ℓ) (ht : ω₀.1 ℓ = true)
    (v : Tor d L → ℝ) (x : Tor d L) :
    (layerMat d L K hd pE T ω₀ ℓ).mulVec v x =
      v (Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) x) := by
  unfold layerMat
  simp [hexp, ht, swapMat_mulVec]

/-- Exact single-layer `L²` drop for `layerMat`. -/
lemma layerMat_ip_drop (hd : 0 < d) (hL : 2 ≤ L) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (ℓ : Fin (nS d L K)) (v : Tor d L → ℝ) :
    ipT d L v v - ipT d L ((layerMat d L K hd pE T ω₀ ℓ).mulVec v)
      ((layerMat d L K hd pE T ω₀ ℓ).mulVec v) =
    if isExposedEdge d L K hd T ω₀ ℓ then 0
    else 2 * pE * (1 - pE) * (v (edgeAt d L K hd ℓ).1 - v (torTip (edgeAt d L K hd ℓ))) ^ 2 := by
  set e := edgeAt d L K hd ℓ
  set u := e.1
  set w := torTip e
  have huw : u ≠ w := torTip_ne hL e
  by_cases hexp : isExposedEdge d L K hd T ω₀ ℓ
  · simp only [hexp, ↓reduceIte]
    cases hbit : ω₀.1 ℓ
    · rw [layerMat_mulVec_of_exposed_false d L K hd pE T ω₀ ℓ hexp hbit v, sub_self]
    · have hEq : ipT d L ((layerMat d L K hd pE T ω₀ ℓ).mulVec v)
          ((layerMat d L K hd pE T ω₀ ℓ).mulVec v) = ipT d L v v := by
        unfold ipT
        simp_rw [layerMat_mulVec_of_exposed_true d L K hd pE T ω₀ ℓ hexp hbit v]
        exact Equiv.sum_comp (Equiv.swap u w) (fun x => v x * v x)
      rw [hEq, sub_self]
  · simp only [hexp, ↓reduceIte]
    unfold ipT
    rw [← Finset.sum_sub_distrib]
    have hother : ∀ x : Tor d L, x ∉ ({u, w} : Finset (Tor d L)) →
        v x * v x - (layerMat d L K hd pE T ω₀ ℓ).mulVec v x *
          (layerMat d L K hd pE T ω₀ ℓ).mulVec v x = 0 := by
      intro x hx
      have hxu : x ≠ u := fun h => hx (by simp [h])
      have hxw : x ≠ w := fun h => hx (by simp [h])
      rw [layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hexp v x,
        Equiv.swap_apply_of_ne_of_ne hxu hxw]
      ring
    rw [← Finset.sum_subset (Finset.subset_univ ({u, w} : Finset (Tor d L)))
        (fun x _ hx => hother x hx),
      Finset.sum_pair huw,
      layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hexp v u,
      layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hexp v w,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring

/-- Exact single-layer `L²` increment `‖M_ℓ v - v‖₂²` on an unexposed layer. -/
lemma layerMat_diff_ip_of_unexposed (hd : 0 < d) (hL : 2 ≤ L) (pE : ℝ) (T : Finset (Tor d L))
    (ω₀ : Cfg d L K) (ℓ : Fin (nS d L K)) (hnot : ¬ isExposedEdge d L K hd T ω₀ ℓ)
    (v : Tor d L → ℝ) :
    ipT d L ((layerMat d L K hd pE T ω₀ ℓ).mulVec v - v)
      ((layerMat d L K hd pE T ω₀ ℓ).mulVec v - v) =
    2 * pE ^ 2 * (v (edgeAt d L K hd ℓ).1 - v (torTip (edgeAt d L K hd ℓ))) ^ 2 := by
  set e := edgeAt d L K hd ℓ
  set u := e.1
  set w := torTip e
  have huw : u ≠ w := torTip_ne hL e
  unfold ipT
  have hother : ∀ x : Tor d L, x ∉ ({u, w} : Finset (Tor d L)) →
      ((layerMat d L K hd pE T ω₀ ℓ).mulVec v - v) x *
        ((layerMat d L K hd pE T ω₀ ℓ).mulVec v - v) x = 0 := by
    intro x hx
    have hxu : x ≠ u := fun h => hx (by simp [h])
    have hxw : x ≠ w := fun h => hx (by simp [h])
    simp only [Pi.sub_apply]
    rw [layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hnot v x,
      Equiv.swap_apply_of_ne_of_ne hxu hxw]
    ring
  rw [← Finset.sum_subset (Finset.subset_univ ({u, w} : Finset (Tor d L)))
      (fun x _ hx => hother x hx),
    Finset.sum_pair huw]
  simp only [Pi.sub_apply]
  rw [layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hnot v u,
    layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hnot v w,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

lemma layerMat_ip_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (ℓ : Fin (nS d L K)) (v : Tor d L → ℝ) :
    ipT d L ((layerMat d L K hd pE T ω₀ ℓ).mulVec v)
      ((layerMat d L K hd pE T ω₀ ℓ).mulVec v) ≤ ipT d L v v := by
  have hdrop := layerMat_ip_drop d L K hd hL pE T ω₀ ℓ v
  have hnn : 0 ≤ if isExposedEdge d L K hd T ω₀ ℓ then (0 : ℝ)
      else 2 * pE * (1 - pE) * (v (edgeAt d L K hd ℓ).1 - v (torTip (edgeAt d L K hd ℓ))) ^ 2 := by
    split_ifs
    · exact le_rfl
    · have : 0 ≤ 1 - pE := by linarith
      positivity
  linarith

lemma matRange_ip_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (v : Tor d L → ℝ) :
    ipT d L ((matRange d L K hd pE T ω₀ a b).mulVec v)
      ((matRange d L K hd pE T ω₀ a b).mulVec v) ≤ ipT d L v v := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; rw [matRange_self, Matrix.one_mulVec]
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; rw [matRange_self, Matrix.one_mulVec]
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [matRange_succ d L K hd pE T ω₀ hle hblt, ← Matrix.mulVec_mulVec]
      exact (layerMat_ip_le d L K hd hL hp0 hp1 T ω₀ ⟨b, hblt⟩ _).trans
        (ih hle (Nat.le_of_succ_le hb))

lemma matRange_transpose_ip_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    (v : Tor d L → ℝ) :
    ipT d L ((matRange d L K hd pE T ω₀ a b).transpose.mulVec v)
      ((matRange d L K hd pE T ω₀ a b).transpose.mulVec v) ≤ ipT d L v v := by
  induction b generalizing v with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; rw [matRange_self, Matrix.transpose_one, Matrix.one_mulVec]
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'; rw [matRange_self, Matrix.transpose_one, Matrix.one_mulVec]
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [matRange_succ d L K hd pE T ω₀ hle hblt, Matrix.transpose_mul,
        layerMat_symm, ← Matrix.mulVec_mulVec]
      exact (ih hle (Nat.le_of_succ_le hb) _).trans
        (layerMat_ip_le d L K hd hL hp0 hp1 T ω₀ ⟨b, hblt⟩ v)

/-- **Unified Algebraic Quiet-Slice Lemma**:
For ANY sequence `v : ℕ → Tor d L → ℝ` of length `nE d L` ordered by an edge bijection
`σ : Fin (nE d L) ≃ TorEdge d L` such that active edges (`∉ B`) dissipate at least
`2 pE (1 - pE) (∇_e v_j)²` and move by at most `2 pE² (∇_e v_j)²` in `L²`, while blocked edges
leave `v` unchanged, the total `L²` drop across the slice dominates `(19/10) pE dirForm B`
at BOTH the start `v 0` and the end `v (nE d L)` of the slice! -/
lemma slice_dirForm_le_of_step_bounds (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (B : Finset (Tor d L)) (σ : Fin (nE d L) ≃ TorEdge d L) (v : ℕ → Tor d L → ℝ)
    (hdrop : ∀ j : Fin (nE d L), (σ j).1 ∉ B ∧ torTip (σ j) ∉ B →
      2 * pE * (1 - pE) * (v j.val (σ j).1 - v j.val (torTip (σ j))) ^ 2 ≤
        ipT d L (v j.val) (v j.val) - ipT d L (v (j.val + 1)) (v (j.val + 1)))
    (hdiff : ∀ j : Fin (nE d L), (σ j).1 ∉ B ∧ torTip (σ j) ∉ B →
      ipT d L (v (j.val + 1) - v j.val) (v (j.val + 1) - v j.val) ≤
        2 * pE ^ 2 * (v j.val (σ j).1 - v j.val (torTip (σ j))) ^ 2)
    (hstay : ∀ j : Fin (nE d L), ¬ ((σ j).1 ∉ B ∧ torTip (σ j) ∉ B) →
      v (j.val + 1) = v j.val) :
    (19 / 10 : ℝ) * pE * dirForm d L B (v 0) ≤
      ipT d L (v 0) (v 0) - ipT d L (v (nE d L)) (v (nE d L)) ∧
    (19 / 10 : ℝ) * pE * dirForm d L B (v (nE d L)) ≤
      ipT d L (v 0) (v 0) - ipT d L (v (nE d L)) (v (nE d L)) := by
  set S_grad : ℝ := ∑ j : Fin (nE d L),
    if (σ j).1 ∉ B ∧ torTip (σ j) ∉ B then (v j.val (σ j).1 - v j.val (torTip (σ j))) ^ 2 else 0
  have hS_nn : 0 ≤ S_grad := Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have htele_ip : ipT d L (v 0) (v 0) - ipT d L (v (nE d L)) (v (nE d L)) =
      ∑ j : Fin (nE d L), (ipT d L (v j.val) (v j.val) - ipT d L (v (j.val + 1)) (v (j.val + 1))) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ipT d L (v j) (v j) - ipT d L (v (j + 1)) (v (j + 1)))]
    induction nE d L with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hdrop_total : 2 * pE * (1 - pE) * S_grad ≤
      ipT d L (v 0) (v 0) - ipT d L (v (nE d L)) (v (nE d L)) := by
    rw [htele_ip, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hact : (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
    · simp only [eq_true hact, ite_true]
      exact hdrop j hact
    · simp only [eq_false hact, ite_false, mul_zero]
      rw [hstay j hact, sub_self]
  have hstep_diff : ∀ j : Fin (nE d L),
      ipT d L (v (j.val + 1) - v j.val) (v (j.val + 1) - v j.val) ≤
      2 * pE ^ 2 * (if (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
        then (v j.val (σ j).1 - v j.val (torTip (σ j))) ^ 2 else 0) := fun j => by
    by_cases hact : (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
    · simp only [eq_true hact, ite_true]; exact hdiff j hact
    · simp only [eq_false hact, ite_false, mul_zero, hstay j hact, sub_self]
      unfold ipT; simp
  have hseg_diff : ∀ a b : ℕ, a ≤ b → b ≤ nE d L →
      ipT d L (v b - v a) (v b - v a) ≤ 2 * (nE d L : ℝ) * pE ^ 2 * S_grad := by
    intro a b hab hb
    have htele : ∀ x : Tor d L, (v b - v a) x = ∑ r ∈ Finset.Ico a b, (v (r + 1) - v r) x := by
      intro x
      simp only [Pi.sub_apply]
      induction b with
      | zero =>
        have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha0; simp
      | succ m ih =>
        by_cases hEq : a = m + 1
        · subst hEq; simp
        · have hle : a ≤ m := by omega
          rw [Finset.sum_Ico_succ_top hle, ← ih hle (Nat.le_of_succ_le hb)]; ring
    have hcs : ∀ x : Tor d L,
        ((v b - v a) x) ^ 2 ≤ ((Finset.Ico a b).card : ℝ) *
          ∑ r ∈ Finset.Ico a b, ((v (r + 1) - v r) x) ^ 2 := fun x => by
      rw [htele x]
      have := sq_sum_le_card_mul_sum_sq (s := Finset.Ico a b) (f := fun r => (v (r + 1) - v r) x)
      simpa using this
    have hcard_le : ((Finset.Ico a b).card : ℝ) ≤ (nE d L : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (show b - a ≤ nE d L by omega)
    calc ipT d L (v b - v a) (v b - v a)
        = ∑ x : Tor d L, ((v b - v a) x) ^ 2 := by
          unfold ipT; refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ x : Tor d L, ((Finset.Ico a b).card : ℝ) *
            ∑ r ∈ Finset.Ico a b, ((v (r + 1) - v r) x) ^ 2 :=
          Finset.sum_le_sum fun x _ => hcs x
      _ = ((Finset.Ico a b).card : ℝ) *
            ∑ r ∈ Finset.Ico a b, ipT d L (v (r + 1) - v r) (v (r + 1) - v r) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          unfold ipT; refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (nE d L : ℝ) * ∑ r ∈ Finset.range (nE d L), ipT d L (v (r + 1) - v r) (v (r + 1) - v r) := by
          have hsub : Finset.Ico a b ⊆ Finset.range (nE d L) := by
            intro r hr; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hb)
          have hnn : ∀ r ∈ Finset.range (nE d L), 0 ≤ ipT d L (v (r + 1) - v r) (v (r + 1) - v r) :=
            fun r _ => Finset.sum_nonneg fun x _ => mul_self_nonneg _
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r hr _ => hnn r hr)
          have hsum_nn : 0 ≤ ∑ r ∈ Finset.Ico a b, ipT d L (v (r + 1) - v r) (v (r + 1) - v r) :=
            Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun x _ => mul_self_nonneg _
          exact mul_le_mul hcard_le hsum_le hsum_nn (Nat.cast_nonneg _)
      _ = (nE d L : ℝ) * ∑ j : Fin (nE d L), ipT d L (v (j.val + 1) - v j.val) (v (j.val + 1) - v j.val) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => ipT d L (v (j + 1) - v j) (v (j + 1) - v j))]
      _ ≤ (nE d L : ℝ) * ∑ j : Fin (nE d L),
            2 * pE ^ 2 * (if (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
              then (v j.val (σ j).1 - v j.val (torTip (σ j))) ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hstep_diff j) (Nat.cast_nonneg _)
      _ = 2 * (nE d L : ℝ) * pE ^ 2 * S_grad := by
          rw [← Finset.mul_sum]; ring
  have hpoint_bound : ∀ (t : ℕ), (t = 0 ∨ t = nE d L) →
      dirForm d L B (v t) ≤ (101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad := by
    intro t ht
    unfold dirForm
    rw [← σ.sum_comp]
    have hterm : ∀ j : Fin (nE d L),
        (if (σ j).1 ∉ B ∧ torTip (σ j) ∉ B then (v t (torTip (σ j)) - v t (σ j).1) ^ 2 else 0) ≤
        (101 / 100 : ℝ) * (if (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
          then (v j.val (σ j).1 - v j.val (torTip (σ j))) ^ 2 else 0) +
        404 * (nE d L : ℝ) * pE ^ 2 * S_grad := by
      intro j
      by_cases hact : (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
      · simp only [eq_true hact, ite_true]
        set u := (σ j).1
        set w := torTip (σ j)
        have huw : u ≠ w := torTip_ne hL (σ j)
        have halg : (v t w - v t u) ^ 2 ≤
            (101 / 100 : ℝ) * (v j.val u - v j.val w) ^ 2 +
            101 * ((v t u - v j.val u) - (v t w - v j.val w)) ^ 2 := by
          have hsq : 0 ≤ ((1 / 10 : ℝ) * (v j.val u - v j.val w) -
              10 * ((v t u - v j.val u) - (v t w - v j.val w))) ^ 2 := sq_nonneg _
          nlinarith
        have hpair : ((v t u - v j.val u) - (v t w - v j.val w)) ^ 2 ≤
            2 * ipT d L (v t - v j.val) (v t - v j.val) := by
          have h1 : ((v t u - v j.val u) - (v t w - v j.val w)) ^ 2 ≤
              2 * ((v t u - v j.val u) ^ 2 + (v t w - v j.val w) ^ 2) := by
            have : 0 ≤ ((v t u - v j.val u) + (v t w - v j.val w)) ^ 2 := sq_nonneg _
            nlinarith
          have h2 : (v t u - v j.val u) ^ 2 + (v t w - v j.val w) ^ 2 ≤
              ipT d L (v t - v j.val) (v t - v j.val) := by
            unfold ipT
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ ({u, w} : Finset (Tor d L)))
              (fun x _ _ => mul_self_nonneg ((v t - v j.val) x))
            rw [Finset.sum_pair huw] at hsum
            simp only [Pi.sub_apply] at hsum ⊢
            have hsq : (v t u - v j.val u) ^ 2 + (v t w - v j.val w) ^ 2 =
                (v t u - v j.val u) * (v t u - v j.val u) + (v t w - v j.val w) * (v t w - v j.val w) := by ring
            linarith
          linarith
        have hdiff_t : ipT d L (v t - v j.val) (v t - v j.val) ≤
            2 * (nE d L : ℝ) * pE ^ 2 * S_grad := by
          rcases ht with rfl | rfl
          · have hsymm : ipT d L (v 0 - v j.val) (v 0 - v j.val) =
                ipT d L (v j.val - v 0) (v j.val - v 0) := by
              unfold ipT; refine Finset.sum_congr rfl fun x _ => by simp only [Pi.sub_apply]; ring
            rw [hsymm]
            exact hseg_diff 0 j.val (Nat.zero_le _) (le_of_lt j.isLt)
          · exact hseg_diff j.val (nE d L) (le_of_lt j.isLt) le_rfl
        have h101 : 101 * ((v t u - v j.val u) - (v t w - v j.val w)) ^ 2 ≤
            404 * (nE d L : ℝ) * pE ^ 2 * S_grad := by linarith [hpair, hdiff_t]
        change (v t w - v t u) ^ 2 ≤
          (101 / 100 : ℝ) * (v j.val u - v j.val w) ^ 2 + 404 * (nE d L : ℝ) * pE ^ 2 * S_grad
        linarith [halg, h101]
      · simp only [hact, ↓reduceIte, mul_zero, zero_add]
        positivity
    calc (∑ j : Fin (nE d L), if (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
            then (v t (torTip (σ j)) - v t (σ j).1) ^ 2 else 0)
        ≤ ∑ j : Fin (nE d L),
            ((101 / 100 : ℝ) * (if (σ j).1 ∉ B ∧ torTip (σ j) ∉ B
              then (v j.val (σ j).1 - v j.val (torTip (σ j))) ^ 2 else 0) +
            404 * (nE d L : ℝ) * pE ^ 2 * S_grad) := Finset.sum_le_sum fun j _ => hterm j
      _ = (101 / 100 : ℝ) * S_grad + (nE d L : ℝ) * (404 * (nE d L : ℝ) * pE ^ 2 * S_grad) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = (101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad := by ring
  have hconst : (19 / 10 : ℝ) * pE * (101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) ≤
      2 * pE * (1 - pE) := by
    have h1 : 101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 102 / 100 := by linarith
    have h2 : (19 / 10 : ℝ) * (102 / 100) ≤ 2 * (1 - pE) := by linarith
    nlinarith
  constructor
  · have h0 := hpoint_bound 0 (Or.inl rfl)
    have hmul : (19 / 10 : ℝ) * pE * dirForm d L B (v 0) ≤
        (19 / 10 : ℝ) * pE * ((101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad) :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    have hmul2 : (19 / 10 : ℝ) * pE * ((101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad) ≤
        2 * pE * (1 - pE) * S_grad := by
      calc (19 / 10 : ℝ) * pE * ((101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad)
          = ((19 / 10 : ℝ) * pE * (101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2)) * S_grad := by ring
        _ ≤ (2 * pE * (1 - pE)) * S_grad := mul_le_mul_of_nonneg_right hconst hS_nn
    linarith
  · have h0 := hpoint_bound (nE d L) (Or.inr rfl)
    have hmul : (19 / 10 : ℝ) * pE * dirForm d L B (v (nE d L)) ≤
        (19 / 10 : ℝ) * pE * ((101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad) :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    have hmul2 : (19 / 10 : ℝ) * pE * ((101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad) ≤
        2 * pE * (1 - pE) * S_grad := by
      calc (19 / 10 : ℝ) * pE * ((101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2) * S_grad)
          = ((19 / 10 : ℝ) * pE * (101 / 100 + 404 * (nE d L : ℝ) ^ 2 * pE ^ 2)) * S_grad := by ring
        _ ≤ (2 * pE * (1 - pE)) * S_grad := mul_le_mul_of_nonneg_right hconst hS_nn
    linarith

/-- Forward one-slice Dirichlet lower bound on a bell-free slice `k`. -/
lemma matRange_slice_dirForm_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (k : Fin K)
    (hbf : isBellFreeSlice d L K hd ω₀ k.val) (v₀ : Tor d L → ℝ) :
    (19 / 10 : ℝ) * pE * dirForm d L (blockedSlice d L K hd T ω₀ k) v₀ ≤
      ipT d L v₀ v₀ -
      ipT d L ((matRange d L K hd pE T ω₀ (k.val * nE d L) ((k.val + 1) * nE d L)).mulVec v₀)
        ((matRange d L K hd pE T ω₀ (k.val * nE d L) ((k.val + 1) * nE d L)).mulVec v₀) := by
  let v : ℕ → Tor d L → ℝ := fun j =>
    (matRange d L K hd pE T ω₀ (k.val * nE d L) (k.val * nE d L + j)).mulVec v₀
  have hv0 : v 0 = v₀ := by simp [v, matRange_self]
  have hvEnd : v (nE d L) =
      (matRange d L K hd pE T ω₀ (k.val * nE d L) ((k.val + 1) * nE d L)).mulVec v₀ := by
    simp only [v, Nat.add_mul, one_mul]
  have hstep : ∀ j : Fin (nE d L),
      v (j.val + 1) = (layerMat d L K hd pE T ω₀ ⟨k.val * nE d L + j.val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩).mulVec (v j.val) := by
    intro j
    have hlt : k.val * nE d L + j.val < nS d L K := by
      have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]
    dsimp only [v]
    rw [← Nat.add_assoc, matRange_succ d L K hd pE T ω₀ (Nat.le_add_right _ _) hlt,
      ← Matrix.mulVec_mulVec]
  have hedge : ∀ j : Fin (nE d L),
      edgeAt d L K hd ⟨k.val * nE d L + j.val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ = torEdgeEquiv d L j := by
    intro j; unfold edgeAt; congr 1; apply Fin.ext
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hexp_iff : ∀ j : Fin (nE d L),
      isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ ↔
      ¬ ((torEdgeEquiv d L j).1 ∉ blockedSlice d L K hd T ω₀ k ∧
         torTip (torEdgeEquiv d L j) ∉ blockedSlice d L K hd T ω₀ k) := by
    intro j
    rw [isExposedEdge_iff, hedge j,
      blockedAt_eq_blockedSlice_of_bellFree d L K hd hL T ω₀ k hbf j.val (le_of_lt j.isLt)]
    tauto
  have hmain := (slice_dirForm_le_of_step_bounds d L hL hp0 hp1 hp_small
    (blockedSlice d L K hd T ω₀ k) (torEdgeEquiv d L) v
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, layerMat_ip_drop d L K hd hL pE T ω₀ _ (v j.val)]
      simp [hnot, hedge j])
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, layerMat_diff_ip_of_unexposed d L K hd hL pE T ω₀ _ hnot (v j.val), hedge j])
    (fun j hnotact => by
      have hexp : isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ := (hexp_iff j).mpr hnotact
      rw [hstep j, layerMat_mulVec_of_exposed_false d L K hd pE T ω₀ _ hexp (hbf j _)])).1
  rwa [hv0, hvEnd] at hmain

/-- Backward one-slice Dirichlet lower bound on a bell-free slice `k` (evaluated at the END
`(matRange (k*nE) ((k+1)*nE))ᵀ *ᵥ v₀` of the reversed slice!). -/
lemma matRange_transpose_slice_dirForm_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (k : Fin K)
    (hbf : isBellFreeSlice d L K hd ω₀ k.val) (v₀ : Tor d L → ℝ) :
    (19 / 10 : ℝ) * pE * dirForm d L (blockedSlice d L K hd T ω₀ k)
      ((matRange d L K hd pE T ω₀ (k.val * nE d L) ((k.val + 1) * nE d L)).transpose.mulVec v₀) ≤
      ipT d L v₀ v₀ -
      ipT d L ((matRange d L K hd pE T ω₀ (k.val * nE d L) ((k.val + 1) * nE d L)).transpose.mulVec v₀)
        ((matRange d L K hd pE T ω₀ (k.val * nE d L) ((k.val + 1) * nE d L)).transpose.mulVec v₀) := by
  let v : ℕ → Tor d L → ℝ := fun j =>
    (matRange d L K hd pE T ω₀ ((k.val + 1) * nE d L - j) ((k.val + 1) * nE d L)).transpose.mulVec v₀
  have hv0 : v 0 = v₀ := by simp [v, matRange_self]
  have hvEnd : v (nE d L) =
      (matRange d L K hd pE T ω₀ (k.val * nE d L) ((k.val + 1) * nE d L)).transpose.mulVec v₀ := by
    have hsub : (k.val + 1) * nE d L - nE d L = k.val * nE d L := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    simp only [v, hsub]
  let revIdx : Fin (nE d L) ≃ Fin (nE d L) := Fin.revPerm
  let σ : Fin (nE d L) ≃ TorEdge d L := revIdx.trans (torEdgeEquiv d L)
  have hstep : ∀ j : Fin (nE d L),
      v (j.val + 1) = (layerMat d L K hd pE T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩).mulVec (v j.val) := by
    intro j
    have hrev : (k.val + 1) * nE d L - (j.val + 1) = k.val * nE d L + (revIdx j).val := by
      simp only [revIdx, Fin.revPerm_apply, Fin.val_rev, Nat.add_mul, one_mul]
      omega
    have hrev1 : (k.val + 1) * nE d L - j.val = (k.val * nE d L + (revIdx j).val) + 1 := by
      have := j.isLt; simp only [revIdx, Fin.revPerm_apply, Fin.val_rev, Nat.add_mul, one_mul]; omega
    have hlt : k.val * nE d L + (revIdx j).val < nS d L K := by
      have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]
    have hle1 : (k.val * nE d L + (revIdx j).val) + 1 ≤ (k.val + 1) * nE d L := by omega
    have hle2 : (k.val + 1) * nE d L ≤ nS d L K := by
      have hk := k.isLt; unfold nS; exact Nat.mul_le_mul_right _ hk
    dsimp only [v]
    rw [hrev, hrev1]
    have hmul := matRange_mul d L K hd pE T ω₀ (a := k.val * nE d L + (revIdx j).val)
      (b := k.val * nE d L + (revIdx j).val + 1) (c := (k.val + 1) * nE d L)
      (Nat.le_succ _) hle1 hle2
    have hone : matRange d L K hd pE T ω₀ (k.val * nE d L + (revIdx j).val)
        (k.val * nE d L + (revIdx j).val + 1) =
        layerMat d L K hd pE T ω₀ ⟨k.val * nE d L + (revIdx j).val, hlt⟩ := by
      rw [matRange_succ d L K hd pE T ω₀ le_rfl hlt, matRange_self, Matrix.mul_one]
    rw [← hmul, hone, Matrix.transpose_mul, layerMat_symm, ← Matrix.mulVec_mulVec]
  have hedge : ∀ j : Fin (nE d L),
      edgeAt d L K hd ⟨k.val * nE d L + (revIdx j).val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ = σ j := by
    intro j; unfold edgeAt σ; simp only [Equiv.trans_apply]; congr 1; apply Fin.ext
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (revIdx j).isLt]
  have hexp_iff : ∀ j : Fin (nE d L),
      isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ ↔
      ¬ ((σ j).1 ∉ blockedSlice d L K hd T ω₀ k ∧ torTip (σ j) ∉ blockedSlice d L K hd T ω₀ k) := by
    intro j
    rw [isExposedEdge_iff, hedge j,
      blockedAt_eq_blockedSlice_of_bellFree d L K hd hL T ω₀ k hbf (revIdx j).val (le_of_lt (revIdx j).isLt)]
    tauto
  have hmain := (slice_dirForm_le_of_step_bounds d L hL hp0 hp1 hp_small
    (blockedSlice d L K hd T ω₀ k) σ v
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, layerMat_ip_drop d L K hd hL pE T ω₀ _ (v j.val)]
      simp [hnot, hedge j])
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, layerMat_diff_ip_of_unexposed d L K hd hL pE T ω₀ _ hnot (v j.val), hedge j])
    (fun j hnotact => by
      have hexp : isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ := (hexp_iff j).mpr hnotact
      rw [hstep j, layerMat_mulVec_of_exposed_false d L K hd pE T ω₀ _ hexp (hbf (revIdx j) _)])).2
  rwa [hv0, hvEnd] at hmain

/-! ### Mid-Window Dirichlet Averages for `Y_fwd` and `Y_bwd` -/

def midWindow (K : ℕ) : Finset ℕ := Finset.Ico (K / 4) (3 * K / 4)

lemma midWindow_card_ge {K : ℕ} (hK : 100 ≤ K) :
    (49 / 100 : ℝ) * (K : ℝ) ≤ ((midWindow K).card : ℝ) := by
  unfold midWindow
  rw [Nat.card_Ico]
  have h1 : 49 * K ≤ 100 * (3 * K / 4 - K / 4) := by omega
  have h2 : (49 : ℝ) * (K : ℝ) ≤ 100 * ((3 * K / 4 - K / 4 : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

lemma midWindow_nonempty {K : ℕ} (hK : 100 ≤ K) : (midWindow K).Nonempty := by
  refine Finset.card_pos.mp ?_
  unfold midWindow; rw [Nat.card_Ico]; omega

def Y_fwd (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) (k : ℕ) : Tor d L → ℝ :=
  (matRange d L K hd pE T ω 0 (k * nE d L)).mulVec (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)

def Y_bwd (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) (k : ℕ) : Tor d L → ℝ :=
  (matRange d L K hd pE T ω (k * nE d L) (nS d L K)).transpose.mulVec
    (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)

lemma Y_fwd_zero_on_blocked (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) (k : Fin K) {v : Tor d L} (hv : v ∈ blockedSlice d L K hd T ω k) :
    Y_fwd d L K hd hp0 hp1 hq0 hq1 T hT ω k.val v = 0 := by
  unfold Y_fwd
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ blockedAt d L K hd T ω 0
  · rw [gExp_eq_zero_on_blocked d L K hd hL hp0 hp1 hq0 hq1 T hT ω hx, mul_zero]
  · have hle : k.val * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ (le_of_lt k.isLt)
    have hz := matRange_block_diag d L K hd hL pE T ω (Nat.zero_le _) hle v x (Or.inr ⟨hx, hv⟩)
    rw [hz, zero_mul]

lemma Y_bwd_zero_on_blocked (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) (k : Fin K) {v : Tor d L} (hv : v ∈ blockedSlice d L K hd T ω k) :
    Y_bwd d L K hd hp0 hp1 hq0 hq1 T hT ω k.val v = 0 := by
  unfold Y_bwd
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ blockedAt d L K hd T ω 0
  · rw [gExp_eq_zero_on_blocked d L K hd hL hp0 hp1 hq0 hq1 T hT ω hx, mul_zero]
  · have hxLast : x ∉ blockedAt d L K hd T ω (Fin.last (nS d L K)) := by
      rwa [blockedAt_last_eq_zero d L K hd hL T ω]
    have hle : k.val * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ (le_of_lt k.isLt)
    have hz := matRange_block_diag d L K hd hL pE T ω hle le_rfl x v (Or.inl ⟨hv, hxLast⟩)
    rw [hz, zero_mul]

lemma ipT_Y_fwd_le (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) {k : ℕ} (hk : k ≤ K) :
    ipT d L (Y_fwd d L K hd hp0 hp1 hq0 hq1 T hT ω k)
      (Y_fwd d L K hd hp0 hp1 hq0 hq1 T hT ω k) ≤
    ipT d L (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)
      (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) :=
  matRange_ip_le d L K hd hL hp0 hp1 T ω (Nat.zero_le _) (Nat.mul_le_mul_right _ hk) _

lemma ipT_Y_bwd_le (hd : 0 < d) (hL : 2 ≤ L) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) {k : ℕ} (hk : k ≤ K) :
    ipT d L (Y_bwd d L K hd hp0 hp1 hq0 hq1 T hT ω k)
      (Y_bwd d L K hd hp0 hp1 hq0 hq1 T hT ω k) ≤
    ipT d L (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω)
      (gExp d L K hd hp0 hp1 hq0 hq1 T hT ω) :=
  matRange_transpose_ip_le d L K hd hL hp0 hp1 T ω (Nat.mul_le_mul_right _ hk) le_rfl _

lemma Y_fwd_bounds (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) {k : ℕ} (hk : k ≤ K) (x : Tor d L) :
    0 ≤ Y_fwd d L K hd hp0 hp1 hq0 hq1 T hT ω k x ∧
    Y_fwd d L K hd hp0 hp1 hq0 hq1 T hT ω k x ≤ 1 := by
  have hg := (fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω).2.2.2.2.1
  have hle : k * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ hk
  unfold Y_fwd
  simp only [Matrix.mulVec, dotProduct]
  constructor
  · exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (matRange_nonneg d L K hd hp0 hp1 T ω (Nat.zero_le _) hle x y) (hg y).1
  · calc (∑ y : Tor d L, matRange d L K hd pE T ω 0 (k * nE d L) x y *
            gExp d L K hd hp0 hp1 hq0 hq1 T hT ω y)
        ≤ ∑ y : Tor d L, matRange d L K hd pE T ω 0 (k * nE d L) x y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).2
            (matRange_nonneg d L K hd hp0 hp1 T ω (Nat.zero_le _) hle x y)
      _ = 1 := by simp [matRange_row_sum d L K hd pE T ω (Nat.zero_le _) hle x]

lemma Y_bwd_bounds (hd : 0 < d) {pE q : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty)
    (ω : Cfg d L K) {k : ℕ} (hk : k ≤ K) (x : Tor d L) :
    0 ≤ Y_bwd d L K hd hp0 hp1 hq0 hq1 T hT ω k x ∧
    Y_bwd d L K hd hp0 hp1 hq0 hq1 T hT ω k x ≤ 1 := by
  have hg := (fExp_spec d L K hd hp0 hp1 hq0 hq1 T hT ω).2.2.2.2.1
  have hle : k * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ hk
  unfold Y_bwd
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  constructor
  · exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (matRange_nonneg d L K hd hp0 hp1 T ω hle le_rfl y x) (hg y).1
  · calc (∑ y : Tor d L, matRange d L K hd pE T ω (k * nE d L) (nS d L K) y x *
            gExp d L K hd hp0 hp1 hq0 hq1 T hT ω y)
        ≤ ∑ y : Tor d L, matRange d L K hd pE T ω (k * nE d L) (nS d L K) y x * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).2
            (matRange_nonneg d L K hd hp0 hp1 T ω hle le_rfl y x)
      _ = 1 := by simp [matRange_col_sum d L K hd pE T ω hle le_rfl x]

/-- Pointwise mid-window Dirichlet average bound for `Y_fwd`:
`(1 / |midWindow K|) * ∑_{k ∈ midWindow K} 1_{bellFree k} D_{B_k}(Y_fwd k) ≤ 3 D(g) / β`. -/
theorem avg_dirForm_Y_fwd_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 100 ≤ K) {β pE q : ℝ}
    (hβ : 0 < β) (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty) (ω : Cfg d L K) :
    ((midWindow K).card : ℝ)⁻¹ *
      (∑ k ∈ midWindow K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
            (Y_fwd d L K hd hp0 (by linarith) hq0 hq1 T hT ω k)
        else 0) ≤
    3 * dissipT d L K hd pE q T ω (gExp d L K hd hp0 (by linarith) hq0 hq1 T hT ω) / β := by
  have hp1' : pE ≤ 1 := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hU_diss := (fExp_spec d L K hd hp0 hp1' hq0 hq1 T hT ω).2.2.2.2.2.2.2.1
  set g := gExp d L K hd hp0 hp1' hq0 hq1 T hT ω
  have hcy_le : ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0)
        (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0) -
      ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω K)
        (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω K) ≤
      2 * dissipT d L K hd pE q T ω g := by
    have h0 : Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0 = g := by
      simp [Y_fwd, matRange_self, g]
    have hK_eq : Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω K =
        (cycleMat d L K hd pE T ω).mulVec g := by
      simp [Y_fwd, cycleMat, nS, g]
    have hU_ip : ipT d L ((Umat d L K hd pE q T ω).mulVec g)
          ((Umat d L K hd pE q T ω).mulVec g) =
        (1 - q) ^ 2 * ipT d L ((cycleMat d L K hd pE T ω).mulVec g)
          ((cycleMat d L K hd pE T ω).mulVec g) := by
      unfold Umat ipT
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h1q_le : (1 - q) ^ 2 ≤ 1 := by nlinarith
    have hip_nn : 0 ≤ ipT d L ((cycleMat d L K hd pE T ω).mulVec g)
        ((cycleMat d L K hd pE T ω).mulVec g) :=
      Finset.sum_nonneg fun x _ => mul_self_nonneg _
    rw [h0, hK_eq]
    nlinarith [hU_diss, hU_ip]
  have hsum_all : (19 / 10 : ℝ) * pE *
      (∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
            (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
        else 0) ≤
      ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0)
        (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0) -
      ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω K)
        (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω K) := by
    have htele : ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0)
          (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0) -
        ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω K)
          (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω K) =
        ∑ k ∈ Finset.range K,
          (ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
            (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k) -
           ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω (k + 1))
            (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω (k + 1))) :=
      sum_range_sub (fun k => ipT d L (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
        (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)) K
    rw [htele, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hklt : k < K := Finset.mem_range.mp hk
    have hstep_eq : Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω (k + 1) =
        (matRange d L K hd pE T ω (k * nE d L) ((k + 1) * nE d L)).mulVec
          (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k) := by
      unfold Y_fwd
      rw [Matrix.mulVec_mulVec,
        matRange_mul d L K hd pE T ω (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ k))
          (Nat.mul_le_mul_right _ hklt)]
    by_cases hbf : isBellFreeSlice d L K hd ω k
    · simp only [hklt, hbf, and_self, ↓reduceDIte]
      rw [hstep_eq]
      exact matRange_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω ⟨k, hklt⟩ hbf _
    · simp only [hklt, hbf, and_false, ↓reduceDIte, mul_zero]
      rw [hstep_eq]
      have := matRange_ip_le d L K hd hL hp0 hp1' T ω
        (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hklt)
        (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
      linarith
  have hsub : midWindow K ⊆ Finset.range K := fun k hk =>
    Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)
  have hmid_le : (∑ k ∈ midWindow K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
      else 0) ≤
    ∑ k ∈ Finset.range K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
      else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
      split_ifs
      · exact dirForm_nonneg d L _ _
      · exact le_rfl
  set S_mid := ∑ k ∈ midWindow K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          (Y_fwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
      else 0
  have hS_mid_nn : 0 ≤ S_mid := Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact dirForm_nonneg d L _ _
    · exact le_rfl
  have hcard := midWindow_card_ge hK
  have hcard_pos : (0 : ℝ) < ((midWindow K).card : ℝ) := by linarith
  have hmain1 : (19 / 10 : ℝ) * ((99 / 100 : ℝ) * (β / (K : ℝ))) * S_mid ≤
      2 * dissipT d L K hd pE q T ω g := by
    have h1 : (19 / 10 : ℝ) * ((99 / 100 : ℝ) * (β / (K : ℝ))) * S_mid ≤
        (19 / 10 : ℝ) * pE * S_mid := by
      have : (19 / 10 : ℝ) * ((99 / 100 : ℝ) * (β / (K : ℝ))) ≤ (19 / 10 : ℝ) * pE := by linarith
      exact mul_le_mul_of_nonneg_right this hS_mid_nn
    have h2 : (19 / 10 : ℝ) * pE * S_mid ≤ 2 * dissipT d L K hd pE q T ω g :=
      (mul_le_mul_of_nonneg_left hmid_le (by positivity)).trans (hsum_all.trans hcy_le)
    linarith
  have hD_nn : 0 ≤ dissipT d L K hd pE q T ω g := by
    have h1 := (exists_fExp_spec d L K hd hp0 hp1' hq0 hq1 T hT ω).1 g
    have h2 : 0 ≤ ipT d L g g := Finset.sum_nonneg fun x _ => mul_self_nonneg _
    nlinarith
  rw [inv_mul_le_iff₀ hcard_pos]
  have hnum : 2 ≤ 3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ))) := by norm_num
  have hstep : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) * S_mid ≤
      (3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ)))) * dissipT d L K hd pE q T ω g := by
    have : 2 * dissipT d L K hd pE q T ω g ≤
        (3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ)))) * dissipT d L K hd pE q T ω g :=
      mul_le_mul_of_nonneg_right hnum hD_nn
    linarith
  have hpos_fac : 0 < (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) := by positivity
  have hS_bound : S_mid ≤ (49 / 100 : ℝ) * (K : ℝ) * (3 * dissipT d L K hd pE q T ω g / β) := by
    have hrew : (3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ)))) *
        dissipT d L K hd pE q T ω g =
        ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) *
        ((49 / 100 : ℝ) * (K : ℝ) * (3 * dissipT d L K hd pE q T ω g / β)) := by
      field_simp [hβ.ne', hKpos.ne']
    rw [hrew] at hstep
    exact le_of_mul_le_mul_left hstep hpos_fac
  have h3D_nn : 0 ≤ 3 * dissipT d L K hd pE q T ω g / β := by positivity
  exact hS_bound.trans (mul_le_mul_of_nonneg_right hcard h3D_nn)

/-- Pointwise mid-window Dirichlet average bound for `Y_bwd`. -/
theorem avg_dirForm_Y_bwd_le (hd : 0 < d) (hL : 2 ≤ L) (hK : 100 ≤ K) {β pE q : ℝ}
    (hβ : 0 < β) (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hq0 : 0 < q) (hq1 : q < 1) (T : Finset (Tor d L)) (hT : T.Nonempty) (ω : Cfg d L K) :
    ((midWindow K).card : ℝ)⁻¹ *
      (∑ k ∈ midWindow K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
            (Y_bwd d L K hd hp0 (by linarith) hq0 hq1 T hT ω k)
        else 0) ≤
    3 * dissipT d L K hd pE q T ω (gExp d L K hd hp0 (by linarith) hq0 hq1 T hT ω) / β := by
  have hp1' : pE ≤ 1 := by linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hUT_diss := (fExp_spec d L K hd hp0 hp1' hq0 hq1 T hT ω).2.2.2.2.2.2.2.2
  set g := gExp d L K hd hp0 hp1' hq0 hq1 T hT ω
  have hcy_le : ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω K)
        (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω K) -
      ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0)
        (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0) ≤
      2 * dissipT d L K hd pE q T ω g := by
    have hK_eq : Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω K = g := by
      simp [Y_bwd, nS, matRange_self, g]
    have h0_eq : Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0 =
        (cycleMat d L K hd pE T ω).transpose.mulVec g := by
      simp [Y_bwd, cycleMat, g]
    have hU_ip : ipT d L ((Umat d L K hd pE q T ω).transpose.mulVec g)
          ((Umat d L K hd pE q T ω).transpose.mulVec g) =
        (1 - q) ^ 2 * ipT d L ((cycleMat d L K hd pE T ω).transpose.mulVec g)
          ((cycleMat d L K hd pE T ω).transpose.mulVec g) := by
      unfold Umat ipT
      simp only [Matrix.transpose_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have h1q_le : (1 - q) ^ 2 ≤ 1 := by nlinarith
    have hip_nn : 0 ≤ ipT d L ((cycleMat d L K hd pE T ω).transpose.mulVec g)
        ((cycleMat d L K hd pE T ω).transpose.mulVec g) :=
      Finset.sum_nonneg fun x _ => mul_self_nonneg _
    rw [hK_eq, h0_eq]
    nlinarith [hUT_diss, hU_ip]
  have hsum_all : (19 / 10 : ℝ) * pE *
      (∑ k ∈ Finset.range K,
        if h : k < K ∧ isBellFreeSlice d L K hd ω k then
          dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
        else 0) ≤
      ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω K)
        (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω K) -
      ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0)
        (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0) := by
    have htele : ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω K)
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω K) -
        ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0)
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω 0) =
        ∑ k ∈ Finset.range K,
          (ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω (k + 1))
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω (k + 1)) -
           ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
            (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)) :=
      sum_range_sub_rev (fun k => ipT d L (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
        (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)) K
    rw [htele, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hklt : k < K := Finset.mem_range.mp hk
    have hstep_eq : Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k =
        (matRange d L K hd pE T ω (k * nE d L) ((k + 1) * nE d L)).transpose.mulVec
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω (k + 1)) := by
      unfold Y_bwd
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
      have hmul := matRange_mul d L K hd pE T ω (a := k * nE d L) (b := (k + 1) * nE d L) (c := nS d L K)
        (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hklt) le_rfl
      rw [hmul]
    by_cases hbf : isBellFreeSlice d L K hd ω k
    · simp only [hklt, hbf, and_self, ↓reduceDIte]
      rw [hstep_eq]
      exact matRange_transpose_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω ⟨k, hklt⟩ hbf _
    · simp only [hklt, hbf, and_false, ↓reduceDIte, mul_zero]
      rw [hstep_eq]
      have := matRange_transpose_ip_le d L K hd hL hp0 hp1' T ω
        (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hklt)
        (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω (k + 1))
      linarith
  have hsub : midWindow K ⊆ Finset.range K := fun k hk =>
    Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hk).2; omega)
  have hmid_le : (∑ k ∈ midWindow K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
      else 0) ≤
    ∑ k ∈ Finset.range K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
      else 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
      split_ifs
      · exact dirForm_nonneg d L _ _
      · exact le_rfl
  set S_mid := ∑ k ∈ midWindow K,
      if h : k < K ∧ isBellFreeSlice d L K hd ω k then
        dirForm d L (blockedSlice d L K hd T ω ⟨k, h.1⟩)
          (Y_bwd d L K hd hp0 hp1' hq0 hq1 T hT ω k)
      else 0
  have hS_mid_nn : 0 ≤ S_mid := Finset.sum_nonneg fun k _ => by
    split_ifs
    · exact dirForm_nonneg d L _ _
    · exact le_rfl
  have hcard := midWindow_card_ge hK
  have hcard_pos : (0 : ℝ) < ((midWindow K).card : ℝ) := by linarith
  have hmain1 : (19 / 10 : ℝ) * ((99 / 100 : ℝ) * (β / (K : ℝ))) * S_mid ≤
      2 * dissipT d L K hd pE q T ω g := by
    have h1 : (19 / 10 : ℝ) * ((99 / 100 : ℝ) * (β / (K : ℝ))) * S_mid ≤
        (19 / 10 : ℝ) * pE * S_mid := by
      have : (19 / 10 : ℝ) * ((99 / 100 : ℝ) * (β / (K : ℝ))) ≤ (19 / 10 : ℝ) * pE := by linarith
      exact mul_le_mul_of_nonneg_right this hS_mid_nn
    have h2 : (19 / 10 : ℝ) * pE * S_mid ≤ 2 * dissipT d L K hd pE q T ω g :=
      (mul_le_mul_of_nonneg_left hmid_le (by positivity)).trans (hsum_all.trans hcy_le)
    linarith
  have hD_nn : 0 ≤ dissipT d L K hd pE q T ω g := by
    have h1 := (exists_fExp_spec d L K hd hp0 hp1' hq0 hq1 T hT ω).1 g
    have h2 : 0 ≤ ipT d L g g := Finset.sum_nonneg fun x _ => mul_self_nonneg _
    nlinarith
  rw [inv_mul_le_iff₀ hcard_pos]
  have hnum : 2 ≤ 3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ))) := by norm_num
  have hstep : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) * S_mid ≤
      (3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ)))) * dissipT d L K hd pE q T ω g := by
    have : 2 * dissipT d L K hd pE q T ω g ≤
        (3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ)))) * dissipT d L K hd pE q T ω g :=
      mul_le_mul_of_nonneg_right hnum hD_nn
    linarith
  have hpos_fac : 0 < (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) := by positivity
  have hS_bound : S_mid ≤ (49 / 100 : ℝ) * (K : ℝ) * (3 * dissipT d L K hd pE q T ω g / β) := by
    have hrew : (3 * ((49 / 100 : ℝ) * ((19 / 10 : ℝ) * (99 / 100 : ℝ)))) *
        dissipT d L K hd pE q T ω g =
        ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) *
        ((49 / 100 : ℝ) * (K : ℝ) * (3 * dissipT d L K hd pE q T ω g / β)) := by
      field_simp [hβ.ne', hKpos.ne']
    rw [hrew] at hstep
    exact le_of_mul_le_mul_left hstep hpos_fac
  have h3D_nn : 0 ≤ 3 * dissipT d L K hd pE q T ω g / β := by positivity
  exact hS_bound.trans (mul_le_mul_of_nonneg_right hcard h3D_nn)

/-! ## Section 2: Killed Propagation `killedFwd` / `killedBwd` and Discrete Nash Decay -/

def killProj (S : Finset (Tor d L)) (v : Tor d L → ℝ) : Tor d L → ℝ :=
  fun y => if y ∈ S then v y else 0

def killedLayer (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) (ℓ : Fin (nS d L K)) (v : Tor d L → ℝ) : Tor d L → ℝ :=
  killProj d L S ((layerMat d L K hd pE T ω₀ ℓ).mulVec v)

/-- Forward killed propagation across layers `a, a+1, ..., b-1`, killing outside `S` after every layer. -/
def killedFwd (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) (a b : ℕ) (v : Tor d L → ℝ) : Tor d L → ℝ :=
  (List.range (b - a)).foldl
    (fun acc r =>
      if h : a + r < nS d L K then killedLayer d L K hd pE T ω₀ S ⟨a + r, h⟩ acc else acc)
    (killProj d L S v)

/-- Backward killed propagation across layers `b-1, b-2, ..., a`, killing outside `S` after every layer. -/
def killedBwd (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) (a b : ℕ) (v : Tor d L → ℝ) : Tor d L → ℝ :=
  (List.range (b - a)).foldl
    (fun acc r =>
      if h : b - 1 - r < nS d L K then killedLayer d L K hd pE T ω₀ S ⟨b - 1 - r, h⟩ acc else acc)
    (killProj d L S v)

omit [NeZero L] in
lemma killProj_idem (S : Finset (Tor d L)) (v : Tor d L → ℝ) :
    killProj d L S (killProj d L S v) = killProj d L S v := by
  funext y; unfold killProj; by_cases hy : y ∈ S <;> simp [hy]

omit [NeZero L] in
lemma killProj_eq_self {S : Finset (Tor d L)} {v : Tor d L → ℝ} (hv : ∀ y ∉ S, v y = 0) :
    killProj d L S v = v := by
  funext y; unfold killProj; by_cases hy : y ∈ S <;> simp [hy, hv]

lemma killedFwd_self (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) (a : ℕ) (v : Tor d L → ℝ) :
    killedFwd d L K hd pE T ω₀ S a a v = killProj d L S v := by
  simp [killedFwd]

lemma killedBwd_self (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) (a : ℕ) (v : Tor d L → ℝ) :
    killedBwd d L K hd pE T ω₀ S a a v = killProj d L S v := by
  simp [killedBwd]

lemma killedFwd_succ (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) {a b : ℕ} (hab : a ≤ b) (hb : b < nS d L K) (v : Tor d L → ℝ) :
    killedFwd d L K hd pE T ω₀ S a (b + 1) v =
      killedLayer d L K hd pE T ω₀ S ⟨b, hb⟩ (killedFwd d L K hd pE T ω₀ S a b v) := by
  unfold killedFwd
  have hsub : b + 1 - a = (b - a) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hadd : a + (b - a) = b := by omega
  simp [hadd, hb]

lemma killedBwd_pred (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) {a b : ℕ} (hab : a < b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ) :
    killedBwd d L K hd pE T ω₀ S a b v =
      killedLayer d L K hd pE T ω₀ S ⟨a, lt_of_lt_of_le hab hb⟩
        (killedBwd d L K hd pE T ω₀ S (a + 1) b v) := by
  unfold killedBwd
  have hsub : b - a = (b - (a + 1)) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsub2 : b - 1 - (b - (a + 1)) = a := by omega
  have ha : a < nS d L K := lt_of_lt_of_le hab hb
  simp [hsub2, ha]

lemma killedFwd_support (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ)
    {y : Tor d L} (hy : y ∉ S) :
    killedFwd d L K hd pE T ω₀ S a b v y = 0 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp [killedFwd_self, killProj, hy]
  | succ b _ =>
    by_cases hEq : a = b + 1
    · subst hEq; simp [killedFwd_self, killProj, hy]
    · rw [killedFwd_succ d L K hd pE T ω₀ S (by omega) (Nat.lt_of_succ_le hb) v]
      simp [killedLayer, killProj, hy]

lemma killedBwd_support (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ)
    {y : Tor d L} (hy : y ∉ S) :
    killedBwd d L K hd pE T ω₀ S a b v y = 0 := by
  by_cases hEq : a = b
  · subst hEq; simp [killedBwd_self, killProj, hy]
  · rw [killedBwd_pred d L K hd pE T ω₀ S (by omega) hb v]
    simp [killedLayer, killProj, hy]

lemma killedFwd_add (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ nS d L K)
    (v : Tor d L → ℝ) :
    killedFwd d L K hd pE T ω₀ S b c (killedFwd d L K hd pE T ω₀ S a b v) =
      killedFwd d L K hd pE T ω₀ S a c v := by
  induction c with
  | zero =>
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero hbc
    subst hb0
    rw [killedFwd_self, killProj_eq_self d L (fun y hy =>
      killedFwd_support d L K hd pE T ω₀ S hab (by omega) v hy)]
  | succ c ih =>
    by_cases hbc' : b = c + 1
    · subst hbc'
      rw [killedFwd_self, killProj_eq_self d L (fun y hy =>
        killedFwd_support d L K hd pE T ω₀ S hab hc v hy)]
    · have hle : b ≤ c := by omega
      have hclt : c < nS d L K := Nat.lt_of_succ_le hc
      rw [killedFwd_succ d L K hd pE T ω₀ S hle hclt,
        killedFwd_succ d L K hd pE T ω₀ S (hab.trans hle) hclt,
        ih hle (Nat.le_of_succ_le hc)]

lemma killedLayer_adjoint (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) (ℓ : Fin (nS d L K)) {u v : Tor d L → ℝ}
    (hu : ∀ y ∉ S, u y = 0) (hv : ∀ y ∉ S, v y = 0) :
    ipT d L (killedLayer d L K hd pE T ω₀ S ℓ u) v =
      ipT d L u (killedLayer d L K hd pE T ω₀ S ℓ v) := by
  unfold ipT killedLayer killProj
  have h1 : ∀ x : Tor d L, (if x ∈ S then ((layerMat d L K hd pE T ω₀ ℓ).mulVec u) x else 0) * v x =
      ((layerMat d L K hd pE T ω₀ ℓ).mulVec u) x * v x := fun x => by
    by_cases hx : x ∈ S <;> simp [hx, hv]
  have h2 : ∀ x : Tor d L, u x * (if x ∈ S then ((layerMat d L K hd pE T ω₀ ℓ).mulVec v) x else 0) =
      u x * ((layerMat d L K hd pE T ω₀ ℓ).mulVec v) x := fun x => by
    by_cases hx : x ∈ S <;> simp [hx, hu]
  simp_rw [h1, h2, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsym := congr_fun (congr_fun (layerMat_symm d L K hd pE T ω₀ ℓ) x) y
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]; ring

lemma killedFwd_adjoint_killedBwd (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω₀ : Cfg d L K)
    (S : Finset (Tor d L)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {u v : Tor d L → ℝ} (hu : ∀ y ∉ S, u y = 0) (hv : ∀ y ∉ S, v y = 0) :
    ipT d L (killedFwd d L K hd pE T ω₀ S a b u) v =
      ipT d L u (killedBwd d L K hd pE T ω₀ S a b v) := by
  suffices h : ∀ (m : ℕ) (a : ℕ), a + m ≤ nS d L K →
      ipT d L (killedFwd d L K hd pE T ω₀ S a (a + m) u) v =
        ipT d L u (killedBwd d L K hd pE T ω₀ S a (a + m) v) by
    have := h (b - a) a (by omega)
    have hadd : a + (b - a) = b := by omega
    rwa [hadd] at this
  intro m
  induction m generalizing u v with
  | zero =>
    intro a _; simp [killedFwd_self, killedBwd_self, killProj_eq_self d L hu, killProj_eq_self d L hv]
  | succ m ih =>
    intro a ham
    have hlt : a < a + (m + 1) := by omega
    rw [killedBwd_pred d L K hd pE T ω₀ S hlt ham v]
    have hsplit := (killedFwd_add d L K hd pE T ω₀ S (a := a) (b := a + 1) (c := a + (m + 1))
      (Nat.le_succ a) (by omega) ham u).symm
    rw [hsplit]
    have hone : killedFwd d L K hd pE T ω₀ S a (a + 1) u =
        killedLayer d L K hd pE T ω₀ S ⟨a, by omega⟩ u := by
      rw [killedFwd_succ d L K hd pE T ω₀ S le_rfl (by omega) u, killedFwd_self, killProj_eq_self d L hu]
    rw [hone]
    have hsup1 : ∀ y ∉ S, killedLayer d L K hd pE T ω₀ S ⟨a, by omega⟩ u y = 0 := fun y hy => by
      simp [killedLayer, killProj, hy]
    have hsup2 : ∀ y ∉ S, killedBwd d L K hd pE T ω₀ S (a + 1) (a + (m + 1)) v y = 0 := fun y hy =>
      killedBwd_support d L K hd pE T ω₀ S (by omega) ham v hy
    have hstep := ih hsup1 hv (a + 1) (by omega)
    have ha1 : a + 1 + m = a + (m + 1) := by omega
    rw [ha1] at hstep
    rw [hstep, killedLayer_adjoint d L K hd pE T ω₀ S ⟨a, by omega⟩ hu hsup2]

lemma killedFwd_nonneg (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) {v : Tor d L → ℝ} (hv : ∀ x, 0 ≤ v x) (y : Tor d L) :
    0 ≤ killedFwd d L K hd pE T ω₀ S a b v y := by
  induction b generalizing y with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp only [killedFwd_self, killProj]; split_ifs
    · exact hv y
    · exact le_rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp only [killedFwd_self, killProj]; split_ifs
      · exact hv y
      · exact le_rfl
    · rw [killedFwd_succ d L K hd pE T ω₀ S (by omega) (Nat.lt_of_succ_le hb) v]
      simp only [killedLayer, killProj]
      split_ifs
      · simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun z _ =>
          mul_nonneg (layerMat_nonneg d L K hd hp0 hp1 T ω₀ _ y z) (ih (by omega) (Nat.le_of_succ_le hb) z)
      · exact le_rfl

lemma killedFwd_le_matRange (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) {v : Tor d L → ℝ} (hv : ∀ x, 0 ≤ v x) (y : Tor d L) :
    killedFwd d L K hd pE T ω₀ S a b v y ≤ (matRange d L K hd pE T ω₀ a b).mulVec v y := by
  induction b generalizing y with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp only [killedFwd_self, killProj, matRange_self, Matrix.one_mulVec]
    split_ifs
    · exact le_rfl
    · exact hv y
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp only [killedFwd_self, killProj, matRange_self, Matrix.one_mulVec]
      split_ifs
      · exact le_rfl
      · exact hv y
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [killedFwd_succ d L K hd pE T ω₀ S hle hblt v,
        matRange_succ d L K hd pE T ω₀ hle hblt, ← Matrix.mulVec_mulVec]
      simp only [killedLayer, killProj]
      have hnn_rhs : 0 ≤ ((layerMat d L K hd pE T ω₀ ⟨b, hblt⟩).mulVec
          ((matRange d L K hd pE T ω₀ a b).mulVec v)) y := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun z _ => mul_nonneg
          (layerMat_nonneg d L K hd hp0 hp1 T ω₀ _ y z)
          (Finset.sum_nonneg fun w _ => mul_nonneg
            (matRange_nonneg d L K hd hp0 hp1 T ω₀ hle (Nat.le_of_succ_le hb) z w) (hv w))
      split_ifs
      · simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
          (ih hle (Nat.le_of_succ_le hb) z) (layerMat_nonneg d L K hd hp0 hp1 T ω₀ _ y z)
      · exact hnn_rhs

lemma killedFwd_sum_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) {v : Tor d L → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∑ y : Tor d L, killedFwd d L K hd pE T ω₀ S a b v y ≤ ∑ y : Tor d L, v y := by
  calc (∑ y : Tor d L, killedFwd d L K hd pE T ω₀ S a b v y)
      ≤ ∑ y : Tor d L, (matRange d L K hd pE T ω₀ a b).mulVec v y :=
        Finset.sum_le_sum fun y _ => killedFwd_le_matRange d L K hd hp0 hp1 T ω₀ S hab hb hv y
    _ = ∑ y : Tor d L, v y := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, matRange_col_sum d L K hd pE T ω₀ hab hb x, one_mul]

lemma killedBwd_nonneg (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) {v : Tor d L → ℝ} (hv : ∀ x, 0 ≤ v x) (y : Tor d L) :
    0 ≤ killedBwd d L K hd pE T ω₀ S a b v y := by
  suffices h : ∀ (m a : ℕ), a + m ≤ nS d L K → ∀ y, 0 ≤ killedBwd d L K hd pE T ω₀ S a (a + m) v y by
    have := h (b - a) a (by omega) y
    have hadd : a + (b - a) = b := by omega
    rwa [hadd] at this
  intro m
  induction m with
  | zero =>
    intro a _ y; simp only [Nat.add_zero, killedBwd_self, killProj]; split_ifs
    · exact hv y
    · exact le_rfl
  | succ m ih =>
    intro a ham y
    rw [killedBwd_pred d L K hd pE T ω₀ S (by omega) ham v]
    simp only [killedLayer, killProj]
    split_ifs
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun z _ => mul_nonneg
        (layerMat_nonneg d L K hd hp0 hp1 T ω₀ _ y z)
        (by
          have hih := ih (a + 1) (by omega) z
          have h1 : a + 1 + m = a + (m + 1) := by omega
          rw [h1] at hih; exact hih)
    · exact le_rfl

lemma killedBwd_le_matRange_transpose (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) {v : Tor d L → ℝ} (hv : ∀ x, 0 ≤ v x) (y : Tor d L) :
    killedBwd d L K hd pE T ω₀ S a b v y ≤ (matRange d L K hd pE T ω₀ a b).transpose.mulVec v y := by
  suffices h : ∀ (m a : ℕ), a + m ≤ nS d L K → ∀ y,
      killedBwd d L K hd pE T ω₀ S a (a + m) v y ≤
        (matRange d L K hd pE T ω₀ a (a + m)).transpose.mulVec v y by
    have := h (b - a) a (by omega) y
    have hadd : a + (b - a) = b := by omega
    rwa [hadd] at this
  intro m
  induction m with
  | zero =>
    intro a _ y
    simp only [Nat.add_zero, killedBwd_self, killProj, matRange_self, Matrix.transpose_one, Matrix.one_mulVec]
    split_ifs
    · exact le_rfl
    · exact hv y
  | succ m ih =>
    intro a ham y
    have ha_lt : a < nS d L K := by omega
    rw [killedBwd_pred d L K hd pE T ω₀ S (by omega) ham v]
    have hmul := matRange_mul d L K hd pE T ω₀ (a := a) (b := a + 1) (c := a + (m + 1))
      (Nat.le_succ a) (by omega) ham
    have hone : matRange d L K hd pE T ω₀ a (a + 1) = layerMat d L K hd pE T ω₀ ⟨a, ha_lt⟩ := by
      rw [matRange_succ d L K hd pE T ω₀ le_rfl ha_lt, matRange_self, Matrix.mul_one]
    rw [← hmul, hone, Matrix.transpose_mul, layerMat_symm, ← Matrix.mulVec_mulVec]
    simp only [killedLayer, killProj]
    have hnn_rhs : 0 ≤ ((layerMat d L K hd pE T ω₀ ⟨a, ha_lt⟩).mulVec
        ((matRange d L K hd pE T ω₀ (a + 1) (a + (m + 1))).transpose.mulVec v)) y := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg
        (layerMat_nonneg d L K hd hp0 hp1 T ω₀ _ y z)
        (Finset.sum_nonneg fun w _ => mul_nonneg
          (matRange_nonneg d L K hd hp0 hp1 T ω₀ (by omega) ham w z) (hv w))
    split_ifs
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (by
          have hih := ih (a + 1) (by omega) z
          have h1 : a + 1 + m = a + (m + 1) := by omega
          rw [h1] at hih; exact hih)
        (layerMat_nonneg d L K hd hp0 hp1 T ω₀ _ y z)
    · exact hnn_rhs

lemma killedBwd_sum_le (hd : 0 < d) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) {v : Tor d L → ℝ} (hv : ∀ x, 0 ≤ v x) :
    ∑ y : Tor d L, killedBwd d L K hd pE T ω₀ S a b v y ≤ ∑ y : Tor d L, v y := by
  calc (∑ y : Tor d L, killedBwd d L K hd pE T ω₀ S a b v y)
      ≤ ∑ y : Tor d L, (matRange d L K hd pE T ω₀ a b).transpose.mulVec v y :=
        Finset.sum_le_sum fun y _ => killedBwd_le_matRange_transpose d L K hd hp0 hp1 T ω₀ S hab hb hv y
    _ = ∑ y : Tor d L, v y := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, matRange_row_sum d L K hd pE T ω₀ hab hb x, one_mul]

lemma killedFwd_zero_on_blocked (hd : 0 < d) (hL : 2 ≤ L) (pE : ℝ) (T : Finset (Tor d L))
    (ω₀ : Cfg d L K) (S : Finset (Tor d L)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {v : Tor d L → ℝ} (hv : ∀ x ∈ blockedAt d L K hd T ω₀ ⟨a, by omega⟩, v x = 0) :
    ∀ x ∈ blockedAt d L K hd T ω₀ ⟨b, Nat.lt_succ_of_le hb⟩,
      killedFwd d L K hd pE T ω₀ S a b v x = 0 := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; intro x hx; simp only [killedFwd_self, killProj]
    split_ifs
    · exact hv x hx
    · rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; intro x hx; simp only [killedFwd_self, killProj]
      split_ifs
      · exact hv x hx
      · rfl
    · intro x hx
      have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [killedFwd_succ d L K hd pE T ω₀ S hle hblt v]
      simp only [killedLayer, killProj]
      split_ifs
      · simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : y ∈ blockedAt d L K hd T ω₀ ⟨b, Nat.lt_succ_of_lt hblt⟩
        · rw [ih hle (Nat.le_of_succ_le hb) hv y hy, mul_zero]
        · rw [layerMat_block_diag d L K hd hL pE T ω₀ ⟨b, hblt⟩ x y (Or.inr ⟨hy, hx⟩), zero_mul]
      · rfl

lemma killedBwd_zero_on_blocked (hd : 0 < d) (hL : 2 ≤ L) (pE : ℝ) (T : Finset (Tor d L))
    (ω₀ : Cfg d L K) (S : Finset (Tor d L)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K)
    {v : Tor d L → ℝ} (hv : ∀ x ∈ blockedAt d L K hd T ω₀ ⟨b, Nat.lt_succ_of_le hb⟩, v x = 0) :
    ∀ x ∈ blockedAt d L K hd T ω₀ ⟨a, by omega⟩,
      killedBwd d L K hd pE T ω₀ S a b v x = 0 := by
  suffices h : ∀ (m a : ℕ) (ham : a + m ≤ nS d L K),
      (∀ x ∈ blockedAt d L K hd T ω₀ ⟨a + m, Nat.lt_succ_of_le ham⟩, v x = 0) →
      ∀ x ∈ blockedAt d L K hd T ω₀ ⟨a, by omega⟩,
        killedBwd d L K hd pE T ω₀ S a (a + m) v x = 0 by
    have hadd : a + (b - a) = b := by omega
    have h1 := h (b - a) a (by omega) (by simpa [hadd] using hv)
    intro x hx; simpa [hadd] using h1 x hx
  intro m
  induction m with
  | zero =>
    intro a _ hv' x hx
    simp only [Nat.add_zero, killedBwd_self, killProj]
    split_ifs
    · exact hv' x hx
    · rfl
  | succ m ih =>
    intro a ham hv' x hx
    have halt : a < nS d L K := by omega
    rw [killedBwd_pred d L K hd pE T ω₀ S (by omega) ham v]
    simp only [killedLayer, killProj]
    split_ifs
    · simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ blockedAt d L K hd T ω₀ ⟨a + 1, Nat.succ_lt_succ halt⟩
      · have h1 : a + 1 + m = a + (m + 1) := by omega
        have hih := ih (a + 1) (by omega) (by simpa [h1] using hv') y hy
        simpa [h1] using congr_arg (fun t => layerMat d L K hd pE T ω₀ ⟨a, halt⟩ x y * t) hih
      · have hsym := congr_fun (congr_fun (layerMat_symm d L K hd pE T ω₀ ⟨a, halt⟩) x) y
        simp only [Matrix.transpose_apply] at hsym
        rw [← hsym, layerMat_block_diag d L K hd hL pE T ω₀ ⟨a, halt⟩ y x (Or.inl ⟨hx, hy⟩), zero_mul]
    · rfl

/-- Single-layer killed `L²` drop and `L²` increment bounds (for ALL four boundary cases of `{u, w}`!). -/
lemma killedLayer_drop_and_diff (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L)) (ℓ : Fin (nS d L K))
    {v : Tor d L → ℝ} (hv : ∀ y ∉ S, v y = 0) :
    (ipT d L (killedLayer d L K hd pE T ω₀ S ℓ v) (killedLayer d L K hd pE T ω₀ S ℓ v) ≤ ipT d L v v) ∧
    (¬ isExposedEdge d L K hd T ω₀ ℓ →
      2 * pE * (1 - pE) * (v (edgeAt d L K hd ℓ).1 - v (torTip (edgeAt d L K hd ℓ))) ^ 2 ≤
        ipT d L v v - ipT d L (killedLayer d L K hd pE T ω₀ S ℓ v)
          (killedLayer d L K hd pE T ω₀ S ℓ v) ∧
      ipT d L (killedLayer d L K hd pE T ω₀ S ℓ v - v) (killedLayer d L K hd pE T ω₀ S ℓ v - v) ≤
        2 * pE ^ 2 * (v (edgeAt d L K hd ℓ).1 - v (torTip (edgeAt d L K hd ℓ))) ^ 2) := by
  have hproj_le : ∀ w : Tor d L → ℝ, ipT d L (killProj d L S w) (killProj d L S w) ≤ ipT d L w w := by
    intro w; unfold ipT killProj
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · simpa using mul_self_nonneg (w x)
  constructor
  · exact (hproj_le _).trans (layerMat_ip_le d L K hd hL hp0 hp1 T ω₀ ℓ v)
  · intro hnot
    set e := edgeAt d L K hd ℓ
    set u := e.1
    set w := torTip e
    have huw : u ≠ w := torTip_ne hL e
    set v' := killedLayer d L K hd pE T ω₀ S ℓ v
    have hother_eq : ∀ x : Tor d L, x ∉ ({u, w} : Finset (Tor d L)) → v' x = v x := by
      intro x hx
      have hxu : x ≠ u := fun h => hx (by simp [h])
      have hxw : x ≠ w := fun h => hx (by simp [h])
      simp only [v', killedLayer, killProj]
      rw [layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hnot v x,
        Equiv.swap_apply_of_ne_of_ne hxu hxw]
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte]; ring
      · simp only [hxS, ↓reduceIte, hv x hxS]
    have hv'u : v' u = if u ∈ S then (1 - pE) * v u + pE * v w else 0 := by
      simp only [v', killedLayer, killProj,
        layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hnot v u]
      dsimp only [u, w, e]; rw [Equiv.swap_apply_left]
    have hv'w : v' w = if w ∈ S then (1 - pE) * v w + pE * v u else 0 := by
      simp only [v', killedLayer, killProj,
        layerMat_mulVec_of_unexposed d L K hd pE T ω₀ ℓ hnot v w]
      dsimp only [u, w, e]; rw [Equiv.swap_apply_right]
    have hdrop_eq : ipT d L v v - ipT d L v' v' =
        (v u * v u - v' u * v' u) + (v w * v w - v' w * v' w) := by
      unfold ipT; rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_subset (Finset.subset_univ ({u, w} : Finset (Tor d L)))
          (fun x _ hx => by rw [hother_eq x hx, sub_self]),
        Finset.sum_pair huw]
    have hdiff_eq : ipT d L (v' - v) (v' - v) =
        (v' u - v u) * (v' u - v u) + (v' w - v w) * (v' w - v w) := by
      unfold ipT
      rw [← Finset.sum_subset (Finset.subset_univ ({u, w} : Finset (Tor d L)))
          (fun x _ hx => by simp [Pi.sub_apply, hother_eq x hx]),
        Finset.sum_pair huw]
      simp [Pi.sub_apply]
    rw [hdrop_eq, hdiff_eq, hv'u, hv'w]
    by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S
    · simp only [huS, hwS, ↓reduceIte]; constructor <;> nlinarith
    · have hvw0 : v w = 0 := hv w hwS
      simp only [huS, hwS, ↓reduceIte, hvw0]
      constructor <;> nlinarith [sq_nonneg (v u), sq_nonneg pE]
    · have hvu0 : v u = 0 := hv u huS
      simp only [huS, hwS, ↓reduceIte, hvu0]
      constructor <;> nlinarith [sq_nonneg (v w), sq_nonneg pE]
    · have hvu0 : v u = 0 := hv u huS
      have hvw0 : v w = 0 := hv w hwS
      simp [huS, hwS, hvu0, hvw0]

lemma killedFwd_ip_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ) :
    ipT d L (killedFwd d L K hd pE T ω₀ S a b v) (killedFwd d L K hd pE T ω₀ S a b v) ≤
      ipT d L v v := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0; rw [killedFwd_self]; unfold ipT killProj
    exact Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; simpa using mul_self_nonneg (v x)
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; rw [killedFwd_self]; unfold ipT killProj
      exact Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; simpa using mul_self_nonneg (v x)
    · have hle : a ≤ b := by omega
      have hblt : b < nS d L K := Nat.lt_of_succ_le hb
      rw [killedFwd_succ d L K hd pE T ω₀ S hle hblt v]
      have hsup : ∀ y ∉ S, killedFwd d L K hd pE T ω₀ S a b v y = 0 := fun y hy =>
        killedFwd_support d L K hd pE T ω₀ S hle (Nat.le_of_succ_le hb) v hy
      exact (killedLayer_drop_and_diff d L K hd hL hp0 hp1 T ω₀ S ⟨b, hblt⟩ hsup).1.trans
        (ih hle (Nat.le_of_succ_le hb))

lemma killedBwd_ip_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ} (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ) :
    ipT d L (killedBwd d L K hd pE T ω₀ S a b v) (killedBwd d L K hd pE T ω₀ S a b v) ≤
      ipT d L v v := by
  suffices h : ∀ (m a : ℕ), a + m ≤ nS d L K →
      ipT d L (killedBwd d L K hd pE T ω₀ S a (a + m) v) (killedBwd d L K hd pE T ω₀ S a (a + m) v) ≤
        ipT d L v v by
    have h1 := h (b - a) a (by omega)
    have hadd : a + (b - a) = b := by omega
    rw [hadd] at h1; exact h1
  intro m
  induction m with
  | zero =>
    intro a _; simp only [Nat.add_zero, killedBwd_self]; unfold ipT killProj
    exact Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; simpa using mul_self_nonneg (v x)
  | succ m ih =>
    intro a ham
    rw [killedBwd_pred d L K hd pE T ω₀ S (by omega) ham v]
    have hsup : ∀ y ∉ S, killedBwd d L K hd pE T ω₀ S (a + 1) (a + (m + 1)) v y = 0 := fun y hy =>
      killedBwd_support d L K hd pE T ω₀ S (by omega) ham v hy
    have h1 := (killedLayer_drop_and_diff d L K hd hL hp0 hp1 T ω₀ S ⟨a, by omega⟩ hsup).1
    have h2 := ih (a + 1) (by omega)
    have ha1 : a + 1 + m = a + (m + 1) := by omega
    rw [ha1] at h2
    exact h1.trans h2

/-- Killed forward one-slice Dirichlet lower bound on a bell-free slice `k`. -/
lemma killedFwd_slice_dirForm_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L)) (k : Fin K)
    (hbf : isBellFreeSlice d L K hd ω₀ k.val) {v₀ : Tor d L → ℝ} (hv₀ : ∀ y ∉ S, v₀ y = 0) :
    (19 / 10 : ℝ) * pE * dirForm d L (blockedSlice d L K hd T ω₀ k) v₀ ≤
      ipT d L v₀ v₀ -
      ipT d L (killedFwd d L K hd pE T ω₀ S (k.val * nE d L) ((k.val + 1) * nE d L) v₀)
        (killedFwd d L K hd pE T ω₀ S (k.val * nE d L) ((k.val + 1) * nE d L) v₀) := by
  let v : ℕ → Tor d L → ℝ := fun j =>
    killedFwd d L K hd pE T ω₀ S (k.val * nE d L) (k.val * nE d L + j) v₀
  have hv0 : v 0 = v₀ := by simp [v, killedFwd_self, killProj_eq_self d L hv₀]
  have hvEnd : v (nE d L) =
      killedFwd d L K hd pE T ω₀ S (k.val * nE d L) ((k.val + 1) * nE d L) v₀ := by
    simp only [v, Nat.add_mul, one_mul]
  have hsup : ∀ j : Fin (nE d L), ∀ y ∉ S, v j.val y = 0 := fun j y hy =>
    killedFwd_support d L K hd pE T ω₀ S (Nat.le_add_right _ _)
      (by have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]) v₀ hy
  have hstep : ∀ j : Fin (nE d L),
      v (j.val + 1) = killedLayer d L K hd pE T ω₀ S ⟨k.val * nE d L + j.val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ (v j.val) := by
    intro j
    have hlt : k.val * nE d L + j.val < nS d L K := by
      have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]
    dsimp only [v]
    rw [← Nat.add_assoc, killedFwd_succ d L K hd pE T ω₀ S (Nat.le_add_right _ _) hlt]
  have hedge : ∀ j : Fin (nE d L),
      edgeAt d L K hd ⟨k.val * nE d L + j.val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ = torEdgeEquiv d L j := by
    intro j; unfold edgeAt; congr 1; apply Fin.ext
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have hexp_iff : ∀ j : Fin (nE d L),
      isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ ↔
      ¬ ((torEdgeEquiv d L j).1 ∉ blockedSlice d L K hd T ω₀ k ∧
         torTip (torEdgeEquiv d L j) ∉ blockedSlice d L K hd T ω₀ k) := by
    intro j
    rw [isExposedEdge_iff, hedge j,
      blockedAt_eq_blockedSlice_of_bellFree d L K hd hL T ω₀ k hbf j.val (le_of_lt j.isLt)]
    tauto
  have hmain := (slice_dirForm_le_of_step_bounds d L hL hp0 hp1 hp_small
    (blockedSlice d L K hd T ω₀ k) (torEdgeEquiv d L) v
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, ← hedge j]
      exact (killedLayer_drop_and_diff d L K hd hL hp0 (by linarith) T ω₀ S _ (hsup j)).2 hnot |>.1)
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, ← hedge j]
      exact (killedLayer_drop_and_diff d L K hd hL hp0 (by linarith) T ω₀ S _ (hsup j)).2 hnot |>.2)
    (fun j hnotact => by
      have hexp : isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + j.val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ := (hexp_iff j).mpr hnotact
      rw [hstep j]; unfold killedLayer
      rw [layerMat_mulVec_of_exposed_false d L K hd pE T ω₀ _ hexp (hbf j _),
        killProj_eq_self d L (hsup j)])).1
  rwa [hv0, hvEnd] at hmain

/-- Killed backward one-slice Dirichlet lower bound on a bell-free slice `k`. -/
lemma killedBwd_slice_dirForm_le (hd : 0 < d) (hL : 2 ≤ L) {pE : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (T : Finset (Tor d L)) (ω₀ : Cfg d L K) (S : Finset (Tor d L)) (k : Fin K)
    (hbf : isBellFreeSlice d L K hd ω₀ k.val) {v₀ : Tor d L → ℝ} (hv₀ : ∀ y ∉ S, v₀ y = 0) :
    (19 / 10 : ℝ) * pE * dirForm d L (blockedSlice d L K hd T ω₀ k) v₀ ≤
      ipT d L v₀ v₀ -
      ipT d L (killedBwd d L K hd pE T ω₀ S (k.val * nE d L) ((k.val + 1) * nE d L) v₀)
        (killedBwd d L K hd pE T ω₀ S (k.val * nE d L) ((k.val + 1) * nE d L) v₀) := by
  let v : ℕ → Tor d L → ℝ := fun j =>
    killedBwd d L K hd pE T ω₀ S ((k.val + 1) * nE d L - j) ((k.val + 1) * nE d L) v₀
  have hv0 : v 0 = v₀ := by simp [v, killedBwd_self, killProj_eq_self d L hv₀]
  have hvEnd : v (nE d L) =
      killedBwd d L K hd pE T ω₀ S (k.val * nE d L) ((k.val + 1) * nE d L) v₀ := by
    have hsub : (k.val + 1) * nE d L - nE d L = k.val * nE d L := by
      rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    simp only [v, hsub]
  let revIdx : Fin (nE d L) ≃ Fin (nE d L) := Fin.revPerm
  let σ : Fin (nE d L) ≃ TorEdge d L := revIdx.trans (torEdgeEquiv d L)
  have hsup : ∀ j : Fin (nE d L), ∀ y ∉ S, v j.val y = 0 := fun j y hy =>
    killedBwd_support d L K hd pE T ω₀ S (Nat.sub_le _ _)
      (by have hk := k.isLt; unfold nS; exact Nat.mul_le_mul_right _ hk) v₀ hy
  have hstep : ∀ j : Fin (nE d L),
      v (j.val + 1) = killedLayer d L K hd pE T ω₀ S ⟨k.val * nE d L + (revIdx j).val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ (v j.val) := by
    intro j
    have hrev : (k.val + 1) * nE d L - (j.val + 1) = k.val * nE d L + (revIdx j).val := by
      simp only [revIdx, Fin.revPerm_apply, Fin.val_rev, Nat.add_mul, one_mul]; omega
    have hrev1 : (k.val + 1) * nE d L - j.val = (k.val * nE d L + (revIdx j).val) + 1 := by
      have := j.isLt; simp only [revIdx, Fin.revPerm_apply, Fin.val_rev, Nat.add_mul, one_mul]; omega
    have hlt : k.val * nE d L + (revIdx j).val < (k.val + 1) * nE d L := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left (revIdx j).isLt _
    have hle2 : (k.val + 1) * nE d L ≤ nS d L K :=
      Nat.mul_le_mul_right _ k.isLt
    dsimp only [v]
    rw [hrev, hrev1]
    exact killedBwd_pred d L K hd pE T ω₀ S hlt hle2 v₀
  have hedge : ∀ j : Fin (nE d L),
      edgeAt d L K hd ⟨k.val * nE d L + (revIdx j).val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ = σ j := by
    intro j; unfold edgeAt σ; simp only [Equiv.trans_apply]; congr 1; apply Fin.ext
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (revIdx j).isLt]
  have hexp_iff : ∀ j : Fin (nE d L),
      isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
        have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ ↔
      ¬ ((σ j).1 ∉ blockedSlice d L K hd T ω₀ k ∧ torTip (σ j) ∉ blockedSlice d L K hd T ω₀ k) := by
    intro j
    rw [isExposedEdge_iff, hedge j,
      blockedAt_eq_blockedSlice_of_bellFree d L K hd hL T ω₀ k hbf (revIdx j).val (le_of_lt (revIdx j).isLt)]
    tauto
  have hmain := (slice_dirForm_le_of_step_bounds d L hL hp0 hp1 hp_small
    (blockedSlice d L K hd T ω₀ k) σ v
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, ← hedge j]
      exact (killedLayer_drop_and_diff d L K hd hL hp0 (by linarith) T ω₀ S _ (hsup j)).2 hnot |>.1)
    (fun j hact => by
      have hnot : ¬ isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ := by
        rw [hexp_iff j]; exact not_not.mpr hact
      rw [hstep j, ← hedge j]
      exact (killedLayer_drop_and_diff d L K hd hL hp0 (by linarith) T ω₀ S _ (hsup j)).2 hnot |>.2)
    (fun j hnotact => by
      have hexp : isExposedEdge d L K hd T ω₀ ⟨k.val * nE d L + (revIdx j).val, by
          have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, (revIdx j).isLt]⟩ := (hexp_iff j).mpr hnotact
      rw [hstep j]; unfold killedLayer
      rw [layerMat_mulVec_of_exposed_false d L K hd pE T ω₀ _ hexp (hbf (revIdx j) _),
        killProj_eq_self d L (hsup j)])).1
  rwa [hv0, hvEnd] at hmain

/-! ## Section 3: Discrete Nash Decay and Pointwise Killed-Kernel Bound -/

/-- **Elementary Discrete Nash Recurrence** (via MVT on `t ↦ t^(-α)`):
If `0 ≤ a k` is nonincreasing, `a 0 ≤ 1`, and on a subset `G ⊆ Finset.range N` with `G.Nonempty`
we have `a (k + 1) ≤ a k - c_step * (a k)^(1 + α)`, then `a N ≤ (α * c_step * |G|)^(-1 / α)`. -/
lemma discrete_nash_decay {α c_step : ℝ} (hα : 0 < α) (hc : 0 < c_step)
    {N : ℕ} (a : ℕ → ℝ) (ha_nn : ∀ k ≤ N, 0 ≤ a k)
    (hmono : ∀ k < N, a (k + 1) ≤ a k)
    (G : Finset ℕ) (hG_sub : G ⊆ Finset.range N) (hG_pos : 0 < G.card)
    (hdec : ∀ k ∈ G, a (k + 1) ≤ a k - c_step * (a k) ^ (1 + α)) :
    a N ≤ (α * c_step * (G.card : ℝ)) ^ (-(1 : ℝ) / α) := by
  by_cases haN : a N ≤ 0
  · exact haN.trans (Real.rpow_nonneg (by positivity) _)
  · push Not at haN
    have hpos : ∀ k ≤ N, 0 < a k := by
      intro k hk
      suffices h : a N ≤ a k from lt_of_lt_of_le haN h
      have : ∀ m, k + m ≤ N → a (k + m) ≤ a k := by
        intro m; induction m with
        | zero => intro _; exact le_rfl
        | succ m ih =>
          intro hkm
          exact (hmono (k + m) (by omega)).trans (ih (by omega))
      simpa [Nat.add_sub_of_le hk] using this (N - k) (by omega)
    have hstep_rpow : ∀ k < N,
        (if k ∈ G then α * c_step else 0) ≤ (a (k + 1)) ^ (-α) - (a k) ^ (-α) := by
      intro k hk
      have hak : 0 < a k := hpos k (le_of_lt hk)
      have hak1 : 0 < a (k + 1) := hpos (k + 1) hk
      have hle : a (k + 1) ≤ a k := hmono k hk
      by_cases hkG : k ∈ G
      · simp only [hkG, ↓reduceIte]
        have hdrop := hdec k hkG
        have hlt : a (k + 1) < a k := by
          have : 0 < c_step * (a k) ^ (1 + α) := mul_pos hc (Real.rpow_pos_of_pos hak _)
          linarith
        have hcont : ContinuousOn (fun t : ℝ => t ^ (-α)) (Set.Icc (a (k + 1)) (a k)) :=
          fun t ht => (Real.continuousAt_rpow_const t (-α) (Or.inl (lt_of_lt_of_le hak1 ht.1).ne')).continuousWithinAt
        have hderiv : ∀ t ∈ Set.Ioo (a (k + 1)) (a k),
            HasDerivAt (fun s : ℝ => s ^ (-α)) (-α * t ^ (-α - 1)) t := fun t ht =>
          Real.hasDerivAt_rpow_const (Or.inl (lt_trans hak1 ht.1).ne')
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-α))
          (fun t => -α * t ^ (-α - 1)) hlt hcont hderiv
        have hcx : c ≤ a k := hc_mem.2.le
        have hc0 : 0 < c := lt_trans hak1 hc_mem.1
        have hpow_le : (a k) ^ (-α - 1) ≤ c ^ (-α - 1) :=
          Real.rpow_le_rpow_of_nonpos hc0 hcx (by linarith)
        have hdiff_eq : (a (k + 1)) ^ (-α) - (a k) ^ (-α) = α * c ^ (-α - 1) * (a k - a (k + 1)) := by
          have hne : a k - a (k + 1) ≠ 0 := sub_ne_zero.mpr hlt.ne'
          have := (eq_div_iff hne).mp hc_eq
          linarith
        have hlb : α * (a k) ^ (-α - 1) * (c_step * (a k) ^ (1 + α)) ≤
            (a (k + 1)) ^ (-α) - (a k) ^ (-α) := by
          rw [hdiff_eq]
          have h1 : α * (a k) ^ (-α - 1) ≤ α * c ^ (-α - 1) :=
            mul_le_mul_of_nonneg_left hpow_le hα.le
          have h2 : c_step * (a k) ^ (1 + α) ≤ a k - a (k + 1) := by linarith
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hcancel : α * (a k) ^ (-α - 1) * (c_step * (a k) ^ (1 + α)) = α * c_step := by
          calc α * (a k) ^ (-α - 1) * (c_step * (a k) ^ (1 + α))
              = α * c_step * ((a k) ^ (-α - 1) * (a k) ^ (1 + α)) := by ring
            _ = α * c_step * (a k) ^ ((-α - 1) + (1 + α)) := by rw [← Real.rpow_add hak]
            _ = α * c_step := by
                have h0 : (-α - 1) + (1 + α) = 0 := by ring
                rw [h0, Real.rpow_zero, mul_one]
        linarith
      · simp only [hkG, ↓reduceIte]
        have := Real.rpow_le_rpow_of_nonpos hak1 hle (show -α ≤ 0 by linarith)
        linarith
    have htele : (a N) ^ (-α) - (a 0) ^ (-α) =
        ∑ k ∈ Finset.range N, ((a (k + 1)) ^ (-α) - (a k) ^ (-α)) :=
      sum_range_sub_rev (fun k => (a k) ^ (-α)) N
    have hsum_lb : α * c_step * (G.card : ℝ) ≤ (a N) ^ (-α) := by
      have h1 : (∑ k ∈ Finset.range N, if k ∈ G then α * c_step else 0) =
          α * c_step * (G.card : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hG_sub, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 := Finset.sum_le_sum fun k hk => hstep_rpow k (Finset.mem_range.mp hk)
      rw [h1, ← htele] at h2
      have ha0_nn : 0 ≤ (a 0) ^ (-α) := Real.rpow_nonneg (ha_nn 0 (Nat.zero_le _)) _
      linarith
    have hGpos' : (0 : ℝ) < α * c_step * (G.card : ℝ) := by
      have : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_pos
      positivity
    have hneg_exp : -(1 : ℝ) / α ≤ 0 := by
      have h1 : 0 < 1 / α := div_pos one_pos hα
      have h2 : -(1 : ℝ) / α = -(1 / α) := by ring
      linarith
    have hinv := Real.rpow_le_rpow_of_nonpos hGpos' hsum_lb hneg_exp
    have hback : ((a N) ^ (-α)) ^ (-(1 : ℝ) / α) = a N := by
      rw [← Real.rpow_mul haN.le]
      have hmul : -α * (-(1 : ℝ) / α) = 1 := by field_simp [hα.ne']
      rw [hmul, Real.rpow_one]
    rwa [hback] at hinv

/-! ### Lifting `Tor d L` to `Lat d` and Applying `TothPuncturedLatticeNashExtension` -/

/-- The lattice cube `{w : Lat d | ∀ j, x₀ j - R ≤ w j ∧ w j ≤ x₀ j + R}`. -/
def cubeBall (x₀ : Lat d) (R : ℕ) : Finset (Lat d) :=
  Fintype.piFinset fun j : Fin d => Finset.Icc (x₀ j - (R : ℤ)) (x₀ j + (R : ℤ))

lemma mem_cubeBall_iff {x₀ w : Lat d} {R : ℕ} :
    w ∈ cubeBall d x₀ R ↔ ∀ j : Fin d, x₀ j - (R : ℤ) ≤ w j ∧ w j ≤ x₀ j + (R : ℤ) := by
  simp [cubeBall, Fintype.mem_piFinset, Finset.mem_Icc]

lemma mem_cubeBall_iff_rho {x₀ w : Lat d} {R : ℕ} :
    w ∈ cubeBall d x₀ R ↔ rho w x₀ ≤ (R : ℝ) := by
  rw [mem_cubeBall_iff, rho_le_iff (Nat.cast_nonneg R)]
  refine forall_congr' fun j => ?_
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (x₀ j : ℝ) - (R : ℝ) ≤ (w j : ℝ) := by exact_mod_cast h1
    have h2' : (w j : ℝ) ≤ (x₀ j : ℝ) + (R : ℝ) := by exact_mod_cast h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h1' : ((x₀ j - (R : ℤ) : ℤ) : ℝ) ≤ (w j : ℝ) := by push_cast; linarith
    have h2' : (w j : ℝ) ≤ ((x₀ j + (R : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

/-- Lift a torus blocked set `B` into the ball of radius `L / 4 + 1` around `x₀` in `Lat d`. -/
def liftBlocked (x₀ : Lat d) (B : Finset (Tor d L)) : Finset (Lat d) :=
  (cubeBall d x₀ (L / 4 + 1)).filter (fun w => red L w ∈ B)

/-- The torus ball of radius `A` around `x : Tor d L`. -/
def ballT (x : Tor d L) (A : ℝ) : Finset (Tor d L) :=
  Finset.univ.filter (fun y : Tor d L => rhoT y x ≤ A)

/-- Indicator vector `δ_x` on `Tor d L`. -/
def deltaT (x : Tor d L) : Tor d L → ℝ := fun y => if y = x then 1 else 0

end DiscretePropagation

end TothCapstone

end
