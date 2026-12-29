import Mathlib
import Conjectures.EdgePublic.TothKilledPropagation
import Conjectures.EdgePublic.TothInfinitelyManyInfiniteOrbits.DiscretePropagation

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset Matrix

section DiscreteEscape

variable (d L K : ℕ) [NeZero L]

/-! ## Section 1: Bell-Free Slice Probabilities and Markov Bounds -/

lemma cfgMass_prob_bit_true (pE q : ℝ) (ℓ : Fin (nS d L K)) :
    (∑ ω : Cfg d L K, if ω.1 ℓ = true then cfgMass d L K pE q ω else 0) = pE := by
  have h1 : (∑ ω : Cfg d L K, if ω.1 ℓ = true then cfgMass d L K pE q ω else 0) =
      (∑ ωE : Fin (nS d L K) → Bool, if ωE ℓ = true then edgeMass d L K pE ωE else 0) *
      (∑ ωP : Tor d L → Bool, pinMass d L q ωP) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ωE _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ωP _ => ?_
    unfold cfgMass; split_ifs <;> ring
  rw [h1, sum_pinMass, mul_one]
  have hsplit : ∀ ωE : Fin (nS d L K) → Bool,
      (if ωE ℓ = true then edgeMass d L K pE ωE else 0) =
      ∏ r : Fin (nS d L K), if r = ℓ then (if ωE r then pE else 0)
        else (if ωE r then pE else 1 - pE) := fun ωE => by
    unfold edgeMass
    rw [← Finset.mul_prod_erase Finset.univ
        (fun r => if r = ℓ then (if ωE r then pE else 0) else (if ωE r then pE else 1 - pE))
        (Finset.mem_univ ℓ),
      ← Finset.mul_prod_erase Finset.univ
        (fun r => if ωE r then pE else 1 - pE) (Finset.mem_univ ℓ)]
    simp only [↓reduceIte]
    have hcongr : (∏ r ∈ Finset.univ.erase ℓ,
        if r = ℓ then (if ωE r then pE else 0) else (if ωE r then pE else 1 - pE)) =
        ∏ r ∈ Finset.univ.erase ℓ, if ωE r then pE else 1 - pE :=
      Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
    rw [hcongr]
    cases ωE ℓ <;> simp
  simp_rw [hsplit]
  rw [← Fintype.prod_sum (fun (r : Fin (nS d L K)) (b : Bool) =>
    if r = ℓ then (if b then pE else 0) else (if b then pE else 1 - pE))]
  rw [Finset.prod_eq_single ℓ]
  · simp
  · intro r _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- For any fixed slice `k < K`, the probability that slice `k` has a bell is at most `nE * pE`. -/
lemma prob_not_bellFreeSlice_le (hd : 0 < d) {pE q : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin K) :
    (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) ≤
      (nE d L : ℝ) * pE := by
  have hle : ∀ ω : Cfg d L K,
      (if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) ≤
      ∑ j : Fin (nE d L),
        if ω.1 ⟨k.val * nE d L + j.val, by
            have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ = true
        then cfgMass d L K pE q ω else 0 := by
    intro ω
    have hm := cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
    by_cases hbf : isBellFreeSlice d L K hd ω k.val
    · simp only [hbf, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ => by split_ifs; exact hm; exact le_rfl
    · simp only [hbf, not_false_eq_true, ↓reduceIte]
      unfold isBellFreeSlice at hbf; push Not at hbf
      rcases hbf with ⟨j0, hj0_lt, hj0_ne⟩
      have hj0_true : ω.1 ⟨k.val * nE d L + j0.val, hj0_lt⟩ = true := by
        cases h : ω.1 ⟨k.val * nE d L + j0.val, hj0_lt⟩
        · exact absurd h hj0_ne
        · rfl
      have hsingle := Finset.single_le_sum (f := fun j : Fin (nE d L) =>
        if ω.1 ⟨k.val * nE d L + j.val, by
            have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ = true
        then cfgMass d L K pE q ω else 0)
        (fun j _ => by split_ifs; exact hm; exact le_rfl) (Finset.mem_univ j0)
      simpa [hj0_true] using hsingle
  calc (∑ ω : Cfg d L K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0)
      ≤ ∑ ω : Cfg d L K, ∑ j : Fin (nE d L),
          if ω.1 ⟨k.val * nE d L + j.val, by
              have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ = true
          then cfgMass d L K pE q ω else 0 := Finset.sum_le_sum fun ω _ => hle ω
    _ = ∑ j : Fin (nE d L), ∑ ω : Cfg d L K,
          if ω.1 ⟨k.val * nE d L + j.val, by
              have hk := k.isLt; unfold nS; nlinarith [nE_pos d L hd, j.isLt]⟩ = true
          then cfgMass d L K pE q ω else 0 := Finset.sum_comm
    _ = ∑ _j : Fin (nE d L), pE :=
          Finset.sum_congr rfl fun j _ => cfgMass_prob_bit_true d L K pE q _
    _ = (nE d L : ℝ) * pE := by simp

/-- Markov bound on the number of non-bell-free slices in `[0, K)`. -/
lemma prob_many_nonBellFree_le (hd : 0 < d) {pE q t : ℝ}
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 < t) :
    (∑ ω : Cfg d L K,
      if t ≤ (((Finset.range K).filter (fun k => ¬ isBellFreeSlice d L K hd ω k)).card : ℝ)
      then cfgMass d L K pE q ω else 0) ≤
    (nS d L K : ℝ) * pE / t := by
  have hmark : t * (∑ ω : Cfg d L K,
      if t ≤ (((Finset.range K).filter (fun k => ¬ isBellFreeSlice d L K hd ω k)).card : ℝ)
      then cfgMass d L K pE q ω else 0) ≤ (nS d L K : ℝ) * pE := by
    rw [Finset.mul_sum]
    have hpt : ∀ ω : Cfg d L K,
        t * (if t ≤ (((Finset.range K).filter (fun k => ¬ isBellFreeSlice d L K hd ω k)).card : ℝ)
          then cfgMass d L K pE q ω else 0) ≤
        ∑ k : Fin K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0 := by
      intro ω
      have hm := cfgMass_nonneg d L K hp0 hp1 hq0 hq1 ω
      have hcard_eq : (∑ k : Fin K, if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0) =
          (((Finset.range K).filter (fun k => ¬ isBellFreeSlice d L K hd ω k)).card : ℝ) *
            cfgMass d L K pE q ω := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if ¬ isBellFreeSlice d L K hd ω k then cfgMass d L K pE q ω else 0),
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_eq]
      by_cases hge : t ≤ (((Finset.range K).filter (fun k => ¬ isBellFreeSlice d L K hd ω k)).card : ℝ)
      · simp only [hge, ↓reduceIte]; exact mul_le_mul_of_nonneg_right hge hm
      · simp only [hge, ↓reduceIte, mul_zero]; positivity
    calc (∑ ω : Cfg d L K, t * (if t ≤ (((Finset.range K).filter (fun k => ¬ isBellFreeSlice d L K hd ω k)).card : ℝ)
            then cfgMass d L K pE q ω else 0))
        ≤ ∑ ω : Cfg d L K, ∑ k : Fin K,
            if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0 :=
          Finset.sum_le_sum fun ω _ => hpt ω
      _ = ∑ k : Fin K, ∑ ω : Cfg d L K,
            if ¬ isBellFreeSlice d L K hd ω k.val then cfgMass d L K pE q ω else 0 := Finset.sum_comm
      _ ≤ ∑ _k : Fin K, (nE d L : ℝ) * pE :=
          Finset.sum_le_sum fun k _ => prob_not_bellFreeSlice_le d L K hd hp0 hp1 hq0 hq1 k
      _ = (nS d L K : ℝ) * pE := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nS, Nat.cast_mul]
          ring
  exact (le_div_iff₀ ht).mpr (by linarith)

/-! ## Section 2: Coupled `(ω, ξ)` Representation of Killed Propagation -/

/-- Hybrid edge bits: keep exposed bits of `ω`, resample unexposed bits from independent `ξ`. -/
def hybridBits (hd : 0 < d) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (ξ : Fin (nS d L K) → Bool) : Fin (nS d L K) → Bool :=
  fun ℓ => if isExposedEdge d L K hd T ω ℓ then ω.1 ℓ else ξ ℓ

def detStep (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    (ℓ : Fin (nS d L K)) (v : Tor d L → ℝ) : Tor d L → ℝ :=
  killProj d L S (fun y => v (layerSwap d L K hd b ℓ y))

def detKilledFwd (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    (a b_end : ℕ) (v : Tor d L → ℝ) : Tor d L → ℝ :=
  (List.range (b_end - a)).foldl
    (fun acc r => if h : a + r < nS d L K then detStep d L K hd S b ⟨a + r, h⟩ acc else acc)
    (killProj d L S v)

def detKilledBwd (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    (a b_end : ℕ) (v : Tor d L → ℝ) : Tor d L → ℝ :=
  (List.range (b_end - a)).foldl
    (fun acc r => if h : b_end - 1 - r < nS d L K then detStep d L K hd S b ⟨b_end - 1 - r, h⟩ acc else acc)
    (killProj d L S v)

def detPosFwd (hd : 0 < d) (b : Fin (nS d L K) → Bool) (a t : ℕ) (x : Tor d L) : Tor d L :=
  (List.range (t - a)).foldl
    (fun acc r => if h : a + r < nS d L K then layerSwap d L K hd b ⟨a + r, h⟩ acc else acc) x

def detPosBwd (hd : 0 < d) (b : Fin (nS d L K) → Bool) (a t : ℕ) (x : Tor d L) : Tor d L :=
  (List.range (t - a)).foldl
    (fun acc r => if h : t - 1 - r < nS d L K then layerSwap d L K hd b ⟨t - 1 - r, h⟩ acc else acc) x

private lemma sum_edgeMass_split_coord (pE : ℝ) (ℓ₀ : Fin (nS d L K))
    (F : (Fin (nS d L K) → Bool) → ℝ)
    (hF : ∀ ξ b, F (Function.update ξ ℓ₀ b) = F ξ) (G : Bool → ℝ) :
    (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ * (F ξ * G (ξ ℓ₀))) =
      ((1 - pE) * G false + pE * G true) *
      (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ * F ξ) := by
  let e : (Fin (nS d L K) → Bool) ≃ Bool × ({r : Fin (nS d L K) // r ≠ ℓ₀} → Bool) :=
    Equiv.piSplitAt ℓ₀ (fun _ => Bool)
  have hedge : ∀ (b : Bool) (ξ' : {r : Fin (nS d L K) // r ≠ ℓ₀} → Bool),
      edgeMass d L K pE (e.symm (b, ξ')) =
        (if b then pE else 1 - pE) *
        ∏ r : {r : Fin (nS d L K) // r ≠ ℓ₀}, if ξ' r then pE else 1 - pE := by
    intro b ξ'; unfold edgeMass
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
    have h0 : e.symm (b, ξ') ℓ₀ = b := by simp [e]
    rw [h0]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase ℓ₀)]
    refine Fintype.prod_equiv
      { toFun := fun r => ⟨r.1, (Finset.mem_erase.mp r.2).1⟩
        invFun := fun r => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩⟩
        left_inv := fun r => Subtype.ext rfl
        right_inv := fun r => Subtype.ext rfl } _ _ fun r => ?_
    have hr : e.symm (b, ξ') r.1 = ξ' ⟨r.1, (Finset.mem_erase.mp r.2).1⟩ := by
      simp [e, (Finset.mem_erase.mp r.2).1]
    rw [hr]; rfl
  have hF_indep : ∀ (b : Bool) (ξ' : {r : Fin (nS d L K) // r ≠ ℓ₀} → Bool),
      F (e.symm (b, ξ')) = F (e.symm (false, ξ')) := by
    intro b ξ'
    have hupd : e.symm (b, ξ') = Function.update (e.symm (false, ξ')) ℓ₀ b := by
      funext r; by_cases hr : r = ℓ₀
      · subst hr; simp [e]
      · simp [e, hr]
    rw [hupd, hF]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hL : ∀ ξ' : {r : Fin (nS d L K) // r ≠ ℓ₀} → Bool,
      edgeMass d L K pE (e.symm (true, ξ')) * (F (e.symm (true, ξ')) * G (e.symm (true, ξ') ℓ₀)) +
      edgeMass d L K pE (e.symm (false, ξ')) * (F (e.symm (false, ξ')) * G (e.symm (false, ξ') ℓ₀)) =
      ((1 - pE) * G false + pE * G true) *
        (edgeMass d L K pE (e.symm (true, ξ')) * F (e.symm (true, ξ')) +
         edgeMass d L K pE (e.symm (false, ξ')) * F (e.symm (false, ξ'))) := fun ξ' => by
    rw [hedge true ξ', hedge false ξ', hF_indep true ξ']
    have ht : e.symm (true, ξ') ℓ₀ = true := by simp [e]
    have hf : e.symm (false, ξ') ℓ₀ = false := by simp [e]
    rw [ht, hf]; simp only [↓reduceIte, Bool.false_eq_true]; ring
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ' _ => hL ξ'

lemma detKilledFwd_self (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    (a : ℕ) (v : Tor d L → ℝ) :
    detKilledFwd d L K hd S b a a v = killProj d L S v := by
  simp [detKilledFwd]

lemma detKilledFwd_succ (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end < nS d L K) (v : Tor d L → ℝ) :
    detKilledFwd d L K hd S b a (b_end + 1) v =
      detStep d L K hd S b ⟨b_end, hb⟩ (detKilledFwd d L K hd S b a b_end v) := by
  unfold detKilledFwd
  have hsub : b_end + 1 - a = (b_end - a) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hadd : a + (b_end - a) = b_end := by omega
  simp [hadd, hb]

lemma detKilledFwd_indep_ge (hd : 0 < d) (S : Finset (Tor d L)) (b₁ b₂ : Fin (nS d L K) → Bool)
    {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K)
    (heq : ∀ ℓ : Fin (nS d L K), a ≤ ℓ.val → ℓ.val < b_end → b₁ ℓ = b₂ ℓ) (v : Tor d L → ℝ) :
    detKilledFwd d L K hd S b₁ a b_end v = detKilledFwd d L K hd S b₂ a b_end v := by
  induction b_end with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha0
    simp [detKilledFwd_self]
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq; simp [detKilledFwd_self]
    · have hle : a ≤ m := by omega
      have hmlt : m < nS d L K := Nat.lt_of_succ_le hb
      rw [detKilledFwd_succ d L K hd S b₁ hle hmlt, detKilledFwd_succ d L K hd S b₂ hle hmlt,
        ih hle (Nat.le_of_succ_le hb) (fun ℓ h1 h2 => heq ℓ h1 (Nat.lt_succ_of_lt h2))]
      unfold detStep layerSwap
      rw [heq ⟨m, hmlt⟩ hle (Nat.lt_succ_self m)]

lemma detKilledBwd_self (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    (a : ℕ) (v : Tor d L → ℝ) :
    detKilledBwd d L K hd S b a a v = killProj d L S v := by
  simp [detKilledBwd]

lemma detKilledBwd_pred (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    {a b_end : ℕ} (hab : a < b_end) (hb : b_end ≤ nS d L K) (v : Tor d L → ℝ) :
    detKilledBwd d L K hd S b a b_end v =
      detStep d L K hd S b ⟨a, lt_of_lt_of_le hab hb⟩ (detKilledBwd d L K hd S b (a + 1) b_end v) := by
  unfold detKilledBwd
  have hsub : b_end - a = (b_end - (a + 1)) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsub2 : b_end - 1 - (b_end - (a + 1)) = a := by omega
  have ha : a < nS d L K := lt_of_lt_of_le hab hb
  simp [hsub2, ha]

lemma detKilledBwd_indep_lt (hd : 0 < d) (S : Finset (Tor d L)) (b₁ b₂ : Fin (nS d L K) → Bool)
    {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K)
    (heq : ∀ ℓ : Fin (nS d L K), a ≤ ℓ.val → ℓ.val < b_end → b₁ ℓ = b₂ ℓ) (v : Tor d L → ℝ) :
    detKilledBwd d L K hd S b₁ a b_end v = detKilledBwd d L K hd S b₂ a b_end v := by
  suffices h : ∀ (m a : ℕ), a + m ≤ nS d L K →
      (∀ ℓ : Fin (nS d L K), a ≤ ℓ.val → ℓ.val < a + m → b₁ ℓ = b₂ ℓ) →
      detKilledBwd d L K hd S b₁ a (a + m) v = detKilledBwd d L K hd S b₂ a (a + m) v by
    have hadd : a + (b_end - a) = b_end := by omega
    have h1 := h (b_end - a) a (by omega) (by simpa [hadd] using heq)
    simpa [hadd] using h1
  intro m
  induction m with
  | zero => intro a _ _; simp [detKilledBwd_self]
  | succ m ih =>
    intro a ham heq'
    rw [detKilledBwd_pred d L K hd S b₁ (by omega) ham, detKilledBwd_pred d L K hd S b₂ (by omega) ham]
    have h1 : a + 1 + m = a + (m + 1) := by omega
    have hrec := ih (a + 1) (by omega) (fun ℓ h1' h2' => heq' ℓ (by omega) (by omega))
    rw [h1] at hrec; rw [hrec]
    unfold detStep layerSwap
    rw [heq' ⟨a, by omega⟩ (by exact le_rfl) (by dsimp; omega)]

/-- Exact expectation representation of `killedFwd` via independent resampling `ξ` on unexposed layers. -/
lemma killedFwd_eq_sum_detKilledFwd (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K)
    (v : Tor d L → ℝ) (y : Tor d L) :
    killedFwd d L K hd pE T ω S a b_end v y =
      ∑ ξ : Fin (nS d L K) → Bool,
        edgeMass d L K pE ξ * detKilledFwd d L K hd S (hybridBits d L K hd T ω ξ) a b_end v y := by
  induction b_end generalizing y with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha0
    simp only [killedFwd_self, detKilledFwd_self, ← Finset.sum_mul, sum_edgeMass, one_mul]
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq
      simp only [killedFwd_self, detKilledFwd_self, ← Finset.sum_mul, sum_edgeMass, one_mul]
    · have hle : a ≤ m := by omega
      have hmlt : m < nS d L K := Nat.lt_of_succ_le hb
      set ℓ : Fin (nS d L K) := ⟨m, hmlt⟩
      rw [killedFwd_succ d L K hd pE T ω S hle hmlt v]
      simp_rw [detKilledFwd_succ d L K hd S _ hle hmlt v]
      by_cases hyS : y ∈ S
      · simp only [killedLayer, detStep, killProj, hyS, ↓reduceIte]
        set y' := Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) y
        by_cases hexp : isExposedEdge d L K hd T ω ℓ
        · cases hbit : ω.1 ℓ
          · rw [layerMat_mulVec_of_exposed_false d L K hd pE T ω ℓ hexp hbit, ih hle (Nat.le_of_succ_le hb) y]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            simp [layerSwap, hybridBits, hexp, hbit, ℓ]
          · rw [layerMat_mulVec_of_exposed_true d L K hd pE T ω ℓ hexp hbit, ih hle (Nat.le_of_succ_le hb) y']
            refine Finset.sum_congr rfl fun ξ _ => ?_
            simp [layerSwap, hybridBits, hexp, hbit, y', ℓ]
        · rw [layerMat_mulVec_of_unexposed d L K hd pE T ω ℓ hexp,
            ih hle (Nat.le_of_succ_le hb) y, ih hle (Nat.le_of_succ_le hb) y']
          have hterm : ∀ ξ : Fin (nS d L K) → Bool,
            detKilledFwd d L K hd S (hybridBits d L K hd T ω ξ) a m v
                (layerSwap d L K hd (hybridBits d L K hd T ω ξ) ℓ y) =
              detKilledFwd d L K hd S (hybridBits d L K hd T ω ξ) a m v y * (if ξ ℓ then 0 else 1) +
              detKilledFwd d L K hd S (hybridBits d L K hd T ω ξ) a m v y' * (if ξ ℓ then 1 else 0) := fun ξ => by
            simp only [layerSwap, hybridBits, eq_false hexp, ite_false, y']
            cases ξ ℓ <;> simp
          change (1 - pE) * _ + pE * _ = ∑ ξ, edgeMass d L K pE ξ *
              detKilledFwd d L K hd S (hybridBits d L K hd T ω ξ) a m v
                (layerSwap d L K hd (hybridBits d L K hd T ω ξ) ℓ y)
          simp_rw [hterm, mul_add, Finset.sum_add_distrib]
          have hind : ∀ w : Tor d L, ∀ ξ b,
              detKilledFwd d L K hd S (hybridBits d L K hd T ω (Function.update ξ ℓ b)) a m v w =
              detKilledFwd d L K hd S (hybridBits d L K hd T ω ξ) a m v w := fun w ξ b => by
            have heq := detKilledFwd_indep_ge d L K hd S
              (hybridBits d L K hd T ω (Function.update ξ ℓ b))
              (hybridBits d L K hd T ω ξ) hle (Nat.le_of_succ_le hb)
              (fun r _ hr => by
                have hne : r ≠ ℓ := fun h => by subst h; exact Nat.lt_irrefl m hr
                simp [hybridBits, hne]) v
            exact congr_fun heq w
          rw [sum_edgeMass_split_coord d L K pE ℓ _ (hind y) (fun b => if b then 0 else 1),
            sum_edgeMass_split_coord d L K pE ℓ _ (hind y') (fun b => if b then 1 else 0)]
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      · simp [killedLayer, detStep, killProj, hyS]

/-- Exact expectation representation of `killedBwd` via independent resampling `ξ` on unexposed layers. -/
lemma killedBwd_eq_sum_detKilledBwd (hd : 0 < d) (pE : ℝ) (T : Finset (Tor d L)) (ω : Cfg d L K)
    (S : Finset (Tor d L)) {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K)
    (v : Tor d L → ℝ) (y : Tor d L) :
    killedBwd d L K hd pE T ω S a b_end v y =
      ∑ ξ : Fin (nS d L K) → Bool,
        edgeMass d L K pE ξ * detKilledBwd d L K hd S (hybridBits d L K hd T ω ξ) a b_end v y := by
  suffices h : ∀ (m a : ℕ), a + m ≤ nS d L K → ∀ y,
      killedBwd d L K hd pE T ω S a (a + m) v y =
        ∑ ξ : Fin (nS d L K) → Bool,
          edgeMass d L K pE ξ * detKilledBwd d L K hd S (hybridBits d L K hd T ω ξ) a (a + m) v y by
    have hadd : a + (b_end - a) = b_end := by omega
    have h1 := h (b_end - a) a (by omega) y
    rwa [hadd] at h1
  intro m
  induction m with
  | zero =>
    intro a _ y
    simp only [Nat.add_zero, killedBwd_self, detKilledBwd_self, ← Finset.sum_mul, sum_edgeMass, one_mul]
  | succ m ih =>
    intro a ham y
    have halt : a < nS d L K := by omega
    set ℓ : Fin (nS d L K) := ⟨a, halt⟩
    rw [killedBwd_pred d L K hd pE T ω S (Nat.lt_add_of_pos_right (Nat.succ_pos m)) ham v]
    simp_rw [detKilledBwd_pred d L K hd S _ (Nat.lt_add_of_pos_right (Nat.succ_pos m)) ham v]
    have ha1 : a + 1 + m = a + (m + 1) := by omega
    by_cases hyS : y ∈ S
    · simp only [killedLayer, detStep, killProj, hyS, ↓reduceIte]
      set y' := Equiv.swap (edgeAt d L K hd ℓ).1 (torTip (edgeAt d L K hd ℓ)) y
      by_cases hexp : isExposedEdge d L K hd T ω ℓ
      · cases hbit : ω.1 ℓ
        · rw [layerMat_mulVec_of_exposed_false d L K hd pE T ω ℓ hexp hbit]
          have hrec := ih (a + 1) (by omega) y; rw [ha1] at hrec; rw [hrec]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          simp [layerSwap, hybridBits, hexp, hbit, ℓ]
        · rw [layerMat_mulVec_of_exposed_true d L K hd pE T ω ℓ hexp hbit]
          have hrec := ih (a + 1) (by omega) y'; rw [ha1] at hrec; rw [hrec]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          simp [layerSwap, hybridBits, hexp, hbit, y', ℓ]
      · rw [layerMat_mulVec_of_unexposed d L K hd pE T ω ℓ hexp]
        have hrec1 := ih (a + 1) (by omega) y; rw [ha1] at hrec1
        have hrec2 := ih (a + 1) (by omega) y'; rw [ha1] at hrec2
        rw [hrec1, hrec2]
        have hterm : ∀ ξ : Fin (nS d L K) → Bool,
            detKilledBwd d L K hd S (hybridBits d L K hd T ω ξ) (a + 1) (a + (m + 1)) v
              (layerSwap d L K hd (hybridBits d L K hd T ω ξ) ℓ y) =
            detKilledBwd d L K hd S (hybridBits d L K hd T ω ξ) (a + 1) (a + (m + 1)) v y *
              (if ξ ℓ then 0 else 1) +
            detKilledBwd d L K hd S (hybridBits d L K hd T ω ξ) (a + 1) (a + (m + 1)) v y' *
              (if ξ ℓ then 1 else 0) := fun ξ => by
          simp only [layerSwap, hybridBits, eq_false hexp, ite_false, y']
          cases ξ ℓ <;> simp
        change (1 - pE) * _ + pE * _ = ∑ ξ, edgeMass d L K pE ξ *
            detKilledBwd d L K hd S (hybridBits d L K hd T ω ξ) (a + 1) (a + (m + 1)) v
              (layerSwap d L K hd (hybridBits d L K hd T ω ξ) ℓ y)
        simp_rw [hterm, mul_add, Finset.sum_add_distrib]
        have hind : ∀ w : Tor d L, ∀ ξ b,
            detKilledBwd d L K hd S (hybridBits d L K hd T ω (Function.update ξ ℓ b)) (a + 1) (a + (m + 1)) v w =
            detKilledBwd d L K hd S (hybridBits d L K hd T ω ξ) (a + 1) (a + (m + 1)) v w := fun w ξ b => by
          have hle1 : a + 1 ≤ a + (m + 1) := by omega
          have heq := detKilledBwd_indep_lt d L K hd S
            (hybridBits d L K hd T ω (Function.update ξ ℓ b))
            (hybridBits d L K hd T ω ξ) hle1 ham
            (fun r hr _ => by
              have hne : r ≠ ℓ := fun h => by subst h; dsimp only [ℓ] at hr; omega
              simp [hybridBits, hne]) v
          exact congr_fun heq w
        rw [sum_edgeMass_split_coord d L K pE ℓ _ (hind y) (fun b => if b then 0 else 1),
          sum_edgeMass_split_coord d L K pE ℓ _ (hind y') (fun b => if b then 1 else 0)]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    · simp [killedLayer, detStep, killProj, hyS]

lemma detPosFwd_self (hd : 0 < d) (b : Fin (nS d L K) → Bool) (a : ℕ) (x : Tor d L) :
    detPosFwd d L K hd b a a x = x := by simp [detPosFwd]

lemma detPosFwd_succ (hd : 0 < d) (b : Fin (nS d L K) → Bool) {a t : ℕ} (hat : a ≤ t)
    (ht : t < nS d L K) (x : Tor d L) :
    detPosFwd d L K hd b a (t + 1) x = layerSwap d L K hd b ⟨t, ht⟩ (detPosFwd d L K hd b a t x) := by
  unfold detPosFwd
  have hsub : t + 1 - a = (t - a) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hadd : a + (t - a) = t := by omega
  simp [hadd, ht]

lemma detPosBwd_self (hd : 0 < d) (b : Fin (nS d L K) → Bool) (a : ℕ) (x : Tor d L) :
    detPosBwd d L K hd b a a x = x := by simp [detPosBwd]

lemma detPosBwd_pred (hd : 0 < d) (b : Fin (nS d L K) → Bool) {a t : ℕ} (hat : a < t)
    (ht : t ≤ nS d L K) (x : Tor d L) :
    detPosBwd d L K hd b a t x =
      layerSwap d L K hd b ⟨a, lt_of_lt_of_le hat ht⟩ (detPosBwd d L K hd b (a + 1) t x) := by
  unfold detPosBwd
  have hsub : t - a = (t - (a + 1)) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hsub2 : t - 1 - (t - (a + 1)) = a := by omega
  have ha : a < nS d L K := lt_of_lt_of_le hat ht
  simp [hsub2, ha]

lemma detKilledFwd_deltaT (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K) (x : Tor d L) :
    detKilledFwd d L K hd S b a b_end (deltaT d L x) =
      if (∀ t ∈ Finset.Icc a b_end, detPosFwd d L K hd b a t x ∈ S)
      then deltaT d L (detPosFwd d L K hd b a b_end x) else 0 := by
  induction b_end with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha0
    funext y; simp only [detKilledFwd_self, detPosFwd_self, Finset.Icc_self, Finset.mem_singleton,
      forall_eq, killProj, deltaT]
    by_cases hyx : y = x
    · subst hyx; by_cases hyS : y ∈ S <;> simp [hyS, deltaT]
    · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;> simp [hxS, hyS, hyx, deltaT]
  | succ m ih =>
    by_cases hEq : a = m + 1
    · subst hEq; funext y
      simp only [detKilledFwd_self, detPosFwd_self, Finset.Icc_self, Finset.mem_singleton,
        forall_eq, killProj, deltaT]
      by_cases hyx : y = x
      · subst hyx; by_cases hyS : y ∈ S <;> simp [hyS, deltaT]
      · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;> simp [hxS, hyS, hyx, deltaT]
    · have hle : a ≤ m := by omega
      have hmlt : m < nS d L K := Nat.lt_of_succ_le hb
      rw [detKilledFwd_succ d L K hd S b hle hmlt, ih hle (Nat.le_of_succ_le hb)]
      have hpos : detPosFwd d L K hd b a (m + 1) x =
          layerSwap d L K hd b ⟨m, hmlt⟩ (detPosFwd d L K hd b a m x) :=
        detPosFwd_succ d L K hd b hle hmlt x
      have hiff : (∀ t ∈ Finset.Icc a (m + 1), detPosFwd d L K hd b a t x ∈ S) ↔
          ((∀ t ∈ Finset.Icc a m, detPosFwd d L K hd b a t x ∈ S) ∧
            detPosFwd d L K hd b a (m + 1) x ∈ S) := by
        constructor
        · intro h; exact ⟨fun t ht => h t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by
            have := (Finset.mem_Icc.mp ht).2; omega⟩), h (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
        · rintro ⟨h1, h2⟩ t ht
          rcases (Finset.mem_Icc.mp ht) with ⟨hlo, hhi⟩
          by_cases htm : t = m + 1
          · subst htm; exact h2
          · exact h1 t (Finset.mem_Icc.mpr ⟨hlo, by omega⟩)
      have hsw_inv : ∀ z : Tor d L,
          layerSwap d L K hd b ⟨m, hmlt⟩ (layerSwap d L K hd b ⟨m, hmlt⟩ z) = z := fun z => by
        unfold layerSwap; cases b ⟨m, hmlt⟩
        · simp
        · simp only [↓reduceIte, Equiv.swap_apply_def]; split_ifs <;> simp_all
      funext y
      rw [if_congr hiff rfl rfl]
      by_cases h1 : ∀ t ∈ Finset.Icc a m, detPosFwd d L K hd b a t x ∈ S
      · by_cases h2 : detPosFwd d L K hd b a (m + 1) x ∈ S
        · simp only [eq_true h1, eq_true h2, and_self, ite_true, detStep, killProj, deltaT]
          have hinv : layerSwap d L K hd b ⟨m, hmlt⟩ y = detPosFwd d L K hd b a m x ↔
              y = detPosFwd d L K hd b a (m + 1) x := by
            rw [hpos]
            exact ⟨fun h => by rw [← h, hsw_inv], fun h => by rw [h, hsw_inv]⟩
          by_cases hy : y = detPosFwd d L K hd b a (m + 1) x
          · rw [hy]; simp only [eq_true h2, ite_true]; simp [hpos, hsw_inv]
          · have hne : layerSwap d L K hd b ⟨m, hmlt⟩ y ≠ detPosFwd d L K hd b a m x :=
              fun hh => hy (hinv.mp hh)
            by_cases hyS : y ∈ S <;> simp [hy, hyS, hne]
        · simp only [eq_true h1, eq_false h2, and_false, ite_true, ite_false, detStep, killProj, deltaT, Pi.zero_apply]
          by_cases hyS : y ∈ S
          · simp only [eq_true hyS, ite_true]
            have hne : layerSwap d L K hd b ⟨m, hmlt⟩ y ≠ detPosFwd d L K hd b a m x := by
              intro hh
              have : y = detPosFwd d L K hd b a (m + 1) x := by rw [hpos, ← hh, hsw_inv]
              exact h2 (this ▸ hyS)
            simp [hne]
          · simp [hyS]
      · simp only [eq_false h1, false_and, ite_false, detStep, killProj, Pi.zero_apply, ite_self]

lemma detKilledBwd_deltaT (hd : 0 < d) (S : Finset (Tor d L)) (b : Fin (nS d L K) → Bool)
    {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K) (x : Tor d L) :
    detKilledBwd d L K hd S b a b_end (deltaT d L x) =
      if (∀ t ∈ Finset.Icc a b_end, detPosBwd d L K hd b t b_end x ∈ S)
      then deltaT d L (detPosBwd d L K hd b a b_end x) else 0 := by
  suffices h : ∀ (m a : ℕ), a + m ≤ nS d L K →
      detKilledBwd d L K hd S b a (a + m) (deltaT d L x) =
        if (∀ t ∈ Finset.Icc a (a + m), detPosBwd d L K hd b t (a + m) x ∈ S)
        then deltaT d L (detPosBwd d L K hd b a (a + m) x) else 0 by
    have hadd : a + (b_end - a) = b_end := by omega
    simpa [hadd] using h (b_end - a) a (by omega)
  intro m
  induction m with
  | zero =>
    intro a _; funext y
    simp only [Nat.add_zero, detKilledBwd_self, detPosBwd_self, Finset.Icc_self, Finset.mem_singleton,
      forall_eq, killProj, deltaT]
    by_cases hyx : y = x
    · subst hyx; by_cases hyS : y ∈ S <;> simp [hyS, deltaT]
    · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;> simp [hxS, hyS, hyx, deltaT]
  | succ m ih =>
    intro a ham
    have halt : a < nS d L K := by omega
    have ha1 : a + 1 + m = a + (m + 1) := by omega
    rw [detKilledBwd_pred d L K hd S b (Nat.lt_add_of_pos_right (Nat.succ_pos m)) ham]
    have hrec := ih (a + 1) (by omega); rw [ha1] at hrec; rw [hrec]
    have hpos : detPosBwd d L K hd b a (a + (m + 1)) x =
        layerSwap d L K hd b ⟨a, halt⟩ (detPosBwd d L K hd b (a + 1) (a + (m + 1)) x) :=
      detPosBwd_pred d L K hd b (Nat.lt_add_of_pos_right (Nat.succ_pos m)) ham x
    have hiff : (∀ t ∈ Finset.Icc a (a + (m + 1)), detPosBwd d L K hd b t (a + (m + 1)) x ∈ S) ↔
        ((∀ t ∈ Finset.Icc (a + 1) (a + (m + 1)), detPosBwd d L K hd b t (a + (m + 1)) x ∈ S) ∧
          detPosBwd d L K hd b a (a + (m + 1)) x ∈ S) := by
      constructor
      · intro h; exact ⟨fun t ht => h t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
          (Finset.mem_Icc.mp ht).2⟩), h a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)⟩
      · rintro ⟨h1, h2⟩ t ht
        rcases Finset.mem_Icc.mp ht with ⟨hlo, hhi⟩
        by_cases hta : t = a
        · subst hta; exact h2
        · exact h1 t (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
    have hsw_inv : ∀ z : Tor d L,
        layerSwap d L K hd b ⟨a, halt⟩ (layerSwap d L K hd b ⟨a, halt⟩ z) = z := fun z => by
      unfold layerSwap; cases b ⟨a, halt⟩
      · simp
      · simp only [↓reduceIte, Equiv.swap_apply_def]; split_ifs <;> simp_all
    funext y
    rw [if_congr hiff rfl rfl]
    by_cases h1 : ∀ t ∈ Finset.Icc (a + 1) (a + (m + 1)), detPosBwd d L K hd b t (a + (m + 1)) x ∈ S
    · by_cases h2 : detPosBwd d L K hd b a (a + (m + 1)) x ∈ S
      · simp only [eq_true h1, eq_true h2, and_self, ite_true, detStep, killProj, deltaT]
        have hinv : layerSwap d L K hd b ⟨a, halt⟩ y = detPosBwd d L K hd b (a + 1) (a + (m + 1)) x ↔
            y = detPosBwd d L K hd b a (a + (m + 1)) x := by
          rw [hpos]
          exact ⟨fun h => by rw [← h, hsw_inv], fun h => by rw [h, hsw_inv]⟩
        by_cases hy : y = detPosBwd d L K hd b a (a + (m + 1)) x
        · rw [hy]; simp only [eq_true h2, ite_true]; simp [hpos, hsw_inv]
        · have hne : layerSwap d L K hd b ⟨a, halt⟩ y ≠ detPosBwd d L K hd b (a + 1) (a + (m + 1)) x :=
            fun hh => hy (hinv.mp hh)
          by_cases hyS : y ∈ S <;> simp [hy, hyS, hne]
      · simp only [eq_true h1, eq_false h2, and_false, ite_true, ite_false, detStep, killProj, deltaT, Pi.zero_apply]
        by_cases hyS : y ∈ S
        · simp only [eq_true hyS, ite_true]
          have hne : layerSwap d L K hd b ⟨a, halt⟩ y ≠ detPosBwd d L K hd b (a + 1) (a + (m + 1)) x := by
            intro hh
            have : y = detPosBwd d L K hd b a (a + (m + 1)) x := by rw [hpos, ← hh, hsw_inv]
            exact h2 (this ▸ hyS)
          simp [hne]
        · simp [hyS]
    · simp only [eq_false h1, false_and, ite_false, detStep, killProj, Pi.zero_apply, ite_self]

/-! ## Section 3: Lattice-Walk Extraction, Counting, and Exponential Escape Bound -/

/-- One torus step in direction `dir : Fin d × Bool` (`true` = `+e_j`, `false` = `-e_j`). -/
def stepDir (x : Tor d L) (dir : Fin d × Bool) : Tor d L :=
  if dir.2 then Function.update x dir.1 (x dir.1 + 1)
  else Function.update x dir.1 (x dir.1 - 1)

/-- The undirected torus edge traversed when stepping from `x` in direction `dir`. -/
def incEdge (x : Tor d L) (dir : Fin d × Bool) : TorEdge d L :=
  if dir.2 then (x, dir.1) else (Function.update x dir.1 (x dir.1 - 1), dir.1)

omit [NeZero L] in
lemma incEdge_swap (x : Tor d L) (dir : Fin d × Bool) :
    Equiv.swap (incEdge d L x dir).1 (torTip (incEdge d L x dir)) x = stepDir d L x dir := by
  rcases dir with ⟨j, sgn⟩
  cases sgn
  · simp only [incEdge, stepDir, Bool.false_eq_true, ↓reduceIte]
    have htip : torTip (Function.update x j (x j - 1), j) = x := by
      funext i; unfold torTip; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [htip, Equiv.swap_apply_right]
  · simp only [incEdge, stepDir, ↓reduceIte, Equiv.swap_apply_left]; rfl

/-- The vertex visited after `r` steps from `x` along `dirs : Fin A → Fin d × Bool`. -/
def walkVertex {A : ℕ} (x : Tor d L) (dirs : Fin A → Fin d × Bool) : ℕ → Tor d L
  | 0 => x
  | r + 1 => if h : r < A then stepDir d L (walkVertex x dirs r) (dirs ⟨r, h⟩) else walkVertex x dirs r

/-- The `r`-th torus edge along the walk `(x, dirs)`. -/
def walkEdge {A : ℕ} (x : Tor d L) (dirs : Fin A → Fin d × Bool) (r : Fin A) : TorEdge d L :=
  incEdge d L (walkVertex d L x dirs r.val) (dirs r)

lemma rhoT_torTip_le_one (e : TorEdge d L) : rhoT (torTip e) e.1 ≤ 1 := by
  rw [rhoT]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _)
    (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (deltaZ_lt _ _)))))]
  by_cases hj : j = e.2
  · subst hj
    have h1 : torTip e e.2 = e.1 e.2 + 1 := by simp [torTip]
    rw [h1]
    have hnat : min (deltaZ (e.1 e.2 + 1) (e.1 e.2)) (L - deltaZ (e.1 e.2 + 1) (e.1 e.2)) ≤ 1 := by
      have hcast := min_deltaZ_intCast_le (L := L) ((e.1 e.2).val + 1) ((e.1 e.2).val)
      have hEq1 : (((e.1 e.2).val + 1 : ℤ) : ZMod L) = e.1 e.2 + 1 := by simp
      have hEq2 : (((e.1 e.2).val : ℤ) : ZMod L) = e.1 e.2 := by simp
      rw [hEq1, hEq2] at hcast
      have habs : (((e.1 e.2).val + 1 : ℤ) - ((e.1 e.2).val : ℤ)).natAbs = 1 := by omega
      rw [habs] at hcast; exact hcast
    have hreal : ((min (deltaZ (e.1 e.2 + 1) (e.1 e.2)) (L - deltaZ (e.1 e.2 + 1) (e.1 e.2)) : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast hnat
    rwa [Nat.cast_min, Nat.cast_sub (le_of_lt (deltaZ_lt _ _))] at hreal
  · have h1 : torTip e j = e.1 j := by simp [torTip, hj]
    rw [h1, deltaZ_self]
    exact (min_le_left _ _).trans (by norm_num)

lemma rhoT_layerSwap_le (hd : 0 < d) (b : Fin (nS d L K) → Bool) (ℓ : Fin (nS d L K)) (x z : Tor d L) :
    rhoT (layerSwap d L K hd b ℓ z) x ≤ rhoT z x + (if layerSwap d L K hd b ℓ z ≠ z then 1 else 0) := by
  by_cases hmv : layerSwap d L K hd b ℓ z = z
  · simp [hmv]
  · simp only [hmv, ne_eq, not_false_eq_true, ↓reduceIte]
    have hdist : rhoT (layerSwap d L K hd b ℓ z) z ≤ 1 := by
      unfold layerSwap at hmv ⊢
      cases hb : b ℓ
      · simp [hb] at hmv
      · simp only [hb, ↓reduceIte] at hmv ⊢
        set e := edgeAt d L K hd ℓ
        by_cases h1 : z = e.1
        · subst h1; rw [Equiv.swap_apply_left]; exact rhoT_torTip_le_one d L e
        · by_cases h2 : z = torTip e
          · subst h2; rw [Equiv.swap_apply_right, rhoT_symm]; exact rhoT_torTip_le_one d L e
          · exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hmv
    exact (rhoT_triangle _ z x).trans (by linarith)

/-- Joint probability that `ω.1 (f r) ∨ ξ (f r) = true` for all `r : Fin A` when `f` is injective. -/
lemma prob_or_bits_eq (pE q : ℝ) {A : ℕ} (f : Fin A → Fin (nS d L K)) (hf : Function.Injective f) :
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
        if (∀ r : Fin A, ω.1 (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0)) =
    (2 * pE - pE ^ 2) ^ A := by
  have hpin : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
        (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
          if (∀ r : Fin A, ω.1 (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0)) =
      ∑ ωE : Fin (nS d L K) → Bool, ∑ ξ : Fin (nS d L K) → Bool,
        edgeMass d L K pE ωE * edgeMass d L K pE ξ *
          (if (∀ r : Fin A, ωE (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ωE _ => ?_
    have hpull : (∑ ωP : Tor d L → Bool, cfgMass d L K pE q (ωE, ωP) *
          (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
            if (∀ r : Fin A, ωE (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0)) =
        edgeMass d L K pE ωE * (∑ ωP : Tor d L → Bool, pinMass d L q ωP) *
          (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
            if (∀ r : Fin A, ωE (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0) := by
      unfold cfgMass
      calc (∑ ωP : Tor d L → Bool, edgeMass d L K pE ωE * pinMass d L q ωP *
              (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
                if (∀ r : Fin A, ωE (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0))
          = (∑ ωP : Tor d L → Bool, edgeMass d L K pE ωE * pinMass d L q ωP) *
              (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
                if (∀ r : Fin A, ωE (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0) := by
            rw [Finset.sum_mul]
        _ = edgeMass d L K pE ωE * (∑ ωP : Tor d L → Bool, pinMass d L q ωP) *
              (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
                if (∀ r : Fin A, ωE (f r) = true ∨ ξ (f r) = true) then (1 : ℝ) else 0) := by
            rw [← Finset.mul_sum]
    rw [hpull, sum_pinMass, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => by ring
  rw [hpin]
  let Simg : Finset (Fin (nS d L K)) := Finset.univ.image f
  have hSimg_card : Simg.card = A := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let pairEquiv : ((Fin (nS d L K) → Bool) × (Fin (nS d L K) → Bool)) ≃
      (Fin (nS d L K) → Bool × Bool) :=
    { toFun := fun p ℓ => (p.1 ℓ, p.2 ℓ)
      invFun := fun g => (fun ℓ => (g ℓ).1, fun ℓ => (g ℓ).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type', ← pairEquiv.symm.sum_comp]
  have hprod : ∀ g : Fin (nS d L K) → Bool × Bool,
      edgeMass d L K pE (pairEquiv.symm g).1 * edgeMass d L K pE (pairEquiv.symm g).2 *
        (if (∀ r : Fin A, (pairEquiv.symm g).1 (f r) = true ∨ (pairEquiv.symm g).2 (f r) = true)
          then (1 : ℝ) else 0) =
      ∏ ℓ : Fin (nS d L K),
        (if (g ℓ).1 then pE else 1 - pE) * (if (g ℓ).2 then pE else 1 - pE) *
        (if ℓ ∈ Simg then (if (g ℓ).1 = true ∨ (g ℓ).2 = true then (1 : ℝ) else 0) else 1) := by
    intro g
    have hiff : (∀ r : Fin A, (g (f r)).1 = true ∨ (g (f r)).2 = true) ↔
        (∀ ℓ ∈ Simg, (g ℓ).1 = true ∨ (g ℓ).2 = true) := by
      simp only [Simg, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [pairEquiv, Equiv.coe_fn_symm_mk]; unfold edgeMass
    congr 1
    rw [if_congr hiff rfl rfl]
    by_cases hall : ∀ ℓ ∈ Simg, (g ℓ).1 = true ∨ (g ℓ).2 = true
    · simp only [eq_true hall, ite_true]
      symm; refine Finset.prod_eq_one fun ℓ _ => ?_
      by_cases hℓ : ℓ ∈ Simg
      · simp [hℓ, hall ℓ hℓ]
      · simp [hℓ]
    · simp only [eq_false hall, ite_false]
      push Not at hall; rcases hall with ⟨ℓ₀, hℓ₀, hno⟩
      symm; refine Finset.prod_eq_zero (Finset.mem_univ ℓ₀) ?_
      simp [hℓ₀, hno.1, hno.2]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (ℓ : Fin (nS d L K)) (bb : Bool × Bool) =>
    (if bb.1 then pE else 1 - pE) * (if bb.2 then pE else 1 - pE) *
    (if ℓ ∈ Simg then (if bb.1 = true ∨ bb.2 = true then (1 : ℝ) else 0) else 1))]
  have hfactor : ∀ ℓ : Fin (nS d L K),
      (∑ bb : Bool × Bool,
        (if bb.1 then pE else 1 - pE) * (if bb.2 then pE else 1 - pE) *
        (if ℓ ∈ Simg then (if bb.1 = true ∨ bb.2 = true then (1 : ℝ) else 0) else 1)) =
      if ℓ ∈ Simg then 2 * pE - pE ^ 2 else 1 := fun ℓ => by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
    by_cases hℓ : ℓ ∈ Simg <;> simp [hℓ] <;> ring
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hSimg_card]

/-- Count of monotone maps `Fin A → Fin K` is at most `(K + A)^A / A!`. -/
lemma card_monotone_fin_le (A : ℕ) :
    (((Finset.univ : Finset (Fin A → Fin K)).filter (fun s => Monotone s)).card : ℝ) ≤
      ((K + A : ℝ) ^ A) / (Nat.factorial A : ℝ) := by
  let φ : (Fin A → Fin K) → Finset (Fin (K + A)) := fun s =>
    Finset.univ.image (fun r : Fin A => ⟨(s r).val + r.val, by omega⟩)
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin A → Fin K)).filter (fun s => Monotone s),
      φ s ∈ (Finset.univ : Finset (Fin (K + A))).powersetCard A := by
    intro s hs
    have hmono : Monotone s := (Finset.mem_filter.mp hs).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective]
    · simp
    · intro r1 r2 hEq
      have hv : (s r1).val + r1.val = (s r2).val + r2.val := congr_arg Fin.val hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono hlt.le; omega
      · have := hmono hgt.le; omega
  have hinj : Set.InjOn φ (((Finset.univ : Finset (Fin A → Fin K)).filter (fun s => Monotone s)) : Set _) := by
    intro s1 hs1 s2 hs2 hEq
    have hm1 : Monotone s1 := (Finset.mem_filter.mp hs1).2
    have hm2 : Monotone s2 := (Finset.mem_filter.mp hs2).2
    let e1 : Fin A ↪o Fin (K + A) :=
      OrderEmbedding.ofStrictMono (fun r : Fin A => ⟨(s1 r).val + r.val, by have := (s1 r).isLt; have := r.isLt; omega⟩)
        (fun r1 r2 hlt => by change (s1 r1).val + r1.val < (s1 r2).val + r2.val; have := hm1 hlt.le; omega)
    let e2 : Fin A ↪o Fin (K + A) :=
      OrderEmbedding.ofStrictMono (fun r : Fin A => ⟨(s2 r).val + r.val, by have := (s2 r).isLt; have := r.isLt; omega⟩)
        (fun r1 r2 hlt => by change (s2 r1).val + r1.val < (s2 r2).val + r2.val; have := hm2 hlt.le; omega)
    have hcard1 : (φ s1).card = A := (Finset.mem_powersetCard.mp (hmaps s1 hs1)).2
    have hord1 : (e1 : Fin A → Fin (K + A)) = (φ s1).orderEmbOfFin hcard1 :=
      Finset.orderEmbOfFin_unique hcard1
        (fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r)) e1.strictMono
    have hord2 : (e2 : Fin A → Fin (K + A)) = (φ s1).orderEmbOfFin hcard1 :=
      Finset.orderEmbOfFin_unique hcard1
        (fun r => by rw [hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)) e2.strictMono
    funext r
    have hval := congr_arg Fin.val (congr_fun (hord1.trans hord2.symm) r)
    change (s1 r).val + r.val = (s2 r).val + r.val at hval
    exact Fin.ext (by omega)
  have hcard_le : ((Finset.univ : Finset (Fin A → Fin K)).filter (fun s => Monotone s)).card ≤
      Nat.choose (K + A) A := by
    calc ((Finset.univ : Finset (Fin A → Fin K)).filter (fun s => Monotone s)).card
        ≤ ((Finset.univ : Finset (Fin (K + A))).powersetCard A).card :=
          Finset.card_le_card_of_injOn φ hmaps hinj
      _ = Nat.choose (K + A) A := by simp
  have hchoose : (Nat.choose (K + A) A : ℝ) * (Nat.factorial A : ℝ) ≤ (K + A : ℝ) ^ A := by
    have hnat : Nat.choose (K + A) A * Nat.factorial A ≤ (K + A) ^ A := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (K + A) A
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (Nat.factorial A : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
  have h1 : (((Finset.univ : Finset (Fin A → Fin K)).filter (fun s => Monotone s)).card : ℝ) ≤
      (Nat.choose (K + A) A : ℝ) := by exact_mod_cast hcard_le
  exact h1.trans ((le_div_iff₀ hfac_pos).mpr hchoose)

/-- Forward escape implies an injective `A`-step lattice move sequence with active bits. -/
private lemma fwd_escape_extract_walk (hd : 0 < d) (hL : 2 ≤ L) {A : ℕ}
    (b : Fin (nS d L K) → Bool) {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K)
    (x : Tor d L)
    (hesc : ∃ t ∈ Finset.Icc a b_end, detPosFwd d L K hd b a t x ∉ ballT d L x (A : ℝ)) :
    ∃ (dirs : Fin A → Fin d × Bool) (slices : Fin A → Fin K),
      Monotone slices ∧
      Function.Injective (fun r : Fin A =>
        (⟨(slices r).val * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
          have hk := (slices r).isLt; have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
          unfold nS; nlinarith [nE_pos d L hd]⟩ :
          Fin (nS d L K))) ∧
      ∀ r : Fin A,
        b ⟨(slices r).val * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
          have hk := (slices r).isLt; have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
          unfold nS; nlinarith [nE_pos d L hd]⟩ = true := by
  let M : Finset ℕ := (Finset.Ico a b_end).filter
    (fun r => detPosFwd d L K hd b a (r + 1) x ≠ detPosFwd d L K hd b a r x)
  have hdist_le : ∀ t, a ≤ t → t ≤ b_end →
      rhoT (detPosFwd d L K hd b a t x) x ≤
        (((Finset.Ico a t).filter (fun r => detPosFwd d L K hd b a (r + 1) x ≠ detPosFwd d L K hd b a r x)).card : ℝ) := by
    intro t hat htb
    induction t with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hat; subst ha0
      simp [detPosFwd_self, rhoT_self]
    | succ m ih =>
      by_cases hEq : a = m + 1
      · subst hEq; simp [detPosFwd_self, rhoT_self]
      · have hle : a ≤ m := by omega
        have hmlt : m < nS d L K := lt_of_lt_of_le (by omega) hb
        rw [detPosFwd_succ d L K hd b hle hmlt x]
        have hstep := rhoT_layerSwap_le d L K hd b ⟨m, hmlt⟩ x (detPosFwd d L K hd b a m x)
        have hrec := ih hle (Nat.le_of_succ_le htb)
        have hcard_eq : ((Finset.Ico a (m + 1)).filter
              (fun r => detPosFwd d L K hd b a (r + 1) x ≠ detPosFwd d L K hd b a r x)).card =
            ((Finset.Ico a m).filter
              (fun r => detPosFwd d L K hd b a (r + 1) x ≠ detPosFwd d L K hd b a r x)).card +
            (if detPosFwd d L K hd b a (m + 1) x ≠ detPosFwd d L K hd b a m x then 1 else 0) := by
          have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.filter_insert]
          have hnot : m ∉ (Finset.Ico a m).filter
              (fun r => detPosFwd d L K hd b a (r + 1) x ≠ detPosFwd d L K hd b a r x) := by
            simp
          split_ifs with hm
          · rw [Finset.card_insert_of_notMem hnot]
          · rfl
        rw [hcard_eq, Nat.cast_add]
        rw [detPosFwd_succ d L K hd b hle hmlt x] at hcard_eq ⊢
        split_ifs at hstep ⊢ <;> push_cast <;> linarith
  have hA_le : A ≤ M.card := by
    rcases hesc with ⟨t, ht, hnotS⟩
    have hgt : (A : ℝ) < rhoT (detPosFwd d L K hd b a t x) x :=
      lt_of_not_ge fun h => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 := hdist_le t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
    have hsub : (Finset.Ico a t).filter (fun r => detPosFwd d L K hd b a (r + 1) x ≠ detPosFwd d L K hd b a r x) ⊆ M :=
      Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Finset.mem_Icc.mp ht).2)
    have h2 : (((Finset.Ico a t).filter (fun r => detPosFwd d L K hd b a (r + 1) x ≠ detPosFwd d L K hd b a r x)).card : ℝ) ≤
        (M.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hlt_nat : A < M.card := by exact_mod_cast (lt_of_lt_of_le hgt (h1.trans h2))
    omega
  let eM : Fin M.card ↪o ℕ := M.orderEmbOfFin rfl
  let tSeq : Fin A → ℕ := fun r => eM ⟨r.val, lt_of_lt_of_le r.isLt hA_le⟩
  have ht_mem : ∀ r : Fin A, tSeq r ∈ M := fun r => Finset.orderEmbOfFin_mem M rfl _
  have ht_lt_nS : ∀ r : Fin A, tSeq r < nS d L K := fun r =>
    lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem r)).1).2 hb
  have ht_strict : StrictMono tSeq := fun r1 r2 hlt => eM.strictMono (by exact hlt)
  have ht_bit : ∀ r : Fin A, b ⟨tSeq r, ht_lt_nS r⟩ = true := by
    intro r
    have hmv := (Finset.mem_filter.mp (ht_mem r)).2
    have hat : a ≤ tSeq r := (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem r)).1).1
    rw [detPosFwd_succ d L K hd b hat (ht_lt_nS r) x] at hmv
    unfold layerSwap at hmv
    cases hbr : b ⟨tSeq r, ht_lt_nS r⟩
    · simp [hbr] at hmv
    · rfl
  have hconst_between : ∀ u v : ℕ, a ≤ u → u ≤ v → v ≤ b_end →
      (∀ s, u ≤ s → s < v → s ∉ M) →
      detPosFwd d L K hd b a v x = detPosFwd d L K hd b a u x := by
    intro u v hau huv hvb hno
    induction v with
    | zero =>
      have hu0 : u = 0 := Nat.eq_zero_of_le_zero huv; subst hu0; rfl
    | succ m ih =>
      by_cases hEq : u = m + 1
      · subst hEq; rfl
      · have hle : u ≤ m := by omega
        have hm_not : m ∉ M := hno m hle (Nat.lt_succ_self m)
        have hfix : detPosFwd d L K hd b a (m + 1) x = detPosFwd d L K hd b a m x := by
          by_contra hne
          exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hne⟩)
        exact hfix.trans (ih hle (Nat.le_of_succ_le hvb) (fun s h1 h2 => hno s h1 (Nat.lt_succ_of_lt h2)))
  let dirs : Fin A → Fin d × Bool := fun r =>
    let e := edgeAt d L K hd ⟨tSeq r, ht_lt_nS r⟩
    if detPosFwd d L K hd b a (tSeq r) x = e.1 then (e.2, true) else (e.2, false)
  let slices : Fin A → Fin K := fun r =>
    ⟨tSeq r / nE d L, (Nat.div_lt_iff_lt_mul (nE_pos d L hd)).mpr (ht_lt_nS r)⟩
  have hwalk_eq : ∀ r : ℕ, (hr : r < A) →
      walkVertex d L x dirs r = detPosFwd d L K hd b a (tSeq ⟨r, hr⟩) x := by
    intro r
    induction r with
    | zero =>
      intro hr
      change x = detPosFwd d L K hd b a (tSeq ⟨0, hr⟩) x
      symm
      trans detPosFwd d L K hd b a a x
      · refine hconst_between a (tSeq ⟨0, hr⟩) le_rfl
          (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem ⟨0, hr⟩)).1).1
          (le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem ⟨0, hr⟩)).1).2) fun s _ hs2 hm => ?_
        have hmem_range : s ∈ Set.range eM := by
          have h1 : Set.range eM = (M : Set ℕ) := Finset.range_orderEmbOfFin M rfl
          rwa [h1]
        rcases hmem_range with ⟨idx, hidx⟩
        have hle_e := eM.monotone (show (⟨0, lt_of_lt_of_le hr hA_le⟩ : Fin M.card) ≤ idx from Fin.mk_le_mk.mpr (Nat.zero_le _))
        change tSeq ⟨0, hr⟩ ≤ eM idx at hle_e
        rw [hidx] at hle_e; omega
      · exact detPosFwd_self d L K hd b a x
    | succ r ih =>
      intro hr
      have hr' : r < A := Nat.lt_of_succ_lt hr
      have hstep_w : walkVertex d L x dirs (r + 1) =
          stepDir d L (detPosFwd d L K hd b a (tSeq ⟨r, hr'⟩) x) (dirs ⟨r, hr'⟩) := by
        simp only [walkVertex, hr', ↓reduceDIte, ih hr']
      have hmv := (Finset.mem_filter.mp (ht_mem ⟨r, hr'⟩)).2
      have hat := (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem ⟨r, hr'⟩)).1).1
      have hsucc_eq := detPosFwd_succ d L K hd b hat (ht_lt_nS ⟨r, hr'⟩) x
      have htr_bit := ht_bit ⟨r, hr'⟩
      set e := edgeAt d L K hd ⟨tSeq ⟨r, hr'⟩, ht_lt_nS ⟨r, hr'⟩⟩
      set z := detPosFwd d L K hd b a (tSeq ⟨r, hr'⟩) x
      have hz_mem : z = e.1 ∨ z = torTip e := by
        by_contra hnot; push Not at hnot
        rw [hsucc_eq] at hmv
        unfold layerSwap at hmv
        simp only [htr_bit, ↓reduceIte] at hmv
        exact hmv (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
      have hstep_eq : stepDir d L z (dirs ⟨r, hr'⟩) = detPosFwd d L K hd b a (tSeq ⟨r, hr'⟩ + 1) x := by
        rw [hsucc_eq]; unfold layerSwap; simp only [htr_bit, ↓reduceIte]
        change stepDir d L z (if z = e.1 then (e.2, true) else (e.2, false)) = Equiv.swap e.1 (torTip e) z
        rcases hz_mem with hz1 | hz2
        · rw [hz1]; simp [stepDir, torTip]
        · have hne : z ≠ e.1 := hz2 ▸ (torTip_ne hL e).symm
          rw [hz2]; simp only [eq_false (torTip_ne hL e).symm, ite_false, stepDir, Bool.false_eq_true, Equiv.swap_apply_right]
          funext i; unfold torTip; by_cases hi : i = e.2
          · subst hi; simp
          · simp [hi]
      rw [hstep_w, hstep_eq]
      symm
      have hlt_t : tSeq ⟨r, hr'⟩ < tSeq ⟨r + 1, hr⟩ := ht_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      refine hconst_between (tSeq ⟨r, hr'⟩ + 1) (tSeq ⟨r + 1, hr⟩) (by omega) (by omega)
        (le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem ⟨r + 1, hr⟩)).1).2) fun s hs1 hs2 hm => ?_
      have hmem_range : s ∈ Set.range eM := by
        have h1 : Set.range eM = (M : Set ℕ) := Finset.range_orderEmbOfFin M rfl
        rwa [h1]
      rcases hmem_range with ⟨idx, hidx⟩
      have hgt1 : r < idx.val := by
        by_contra hle; push Not at hle
        have := eM.monotone (show idx ≤ ⟨r, lt_of_lt_of_le hr' hA_le⟩ from Fin.mk_le_mk.mpr (by omega))
        change eM idx ≤ tSeq ⟨r, hr'⟩ at this; omega
      have hlt2 : idx.val < r + 1 := by
        by_contra hge; push Not at hge
        have := eM.monotone (show (⟨r + 1, lt_of_lt_of_le hr hA_le⟩ : Fin M.card) ≤ idx from Fin.mk_le_mk.mpr (by omega))
        change tSeq ⟨r + 1, hr⟩ ≤ eM idx at this; omega
      omega
  have hedge_eq : ∀ r : Fin A, walkEdge d L x dirs r = edgeAt d L K hd ⟨tSeq r, ht_lt_nS r⟩ := by
    intro r
    unfold walkEdge
    rw [hwalk_eq r.val r.isLt]
    have hmv := (Finset.mem_filter.mp (ht_mem r)).2
    have hat := (Finset.mem_Ico.mp (Finset.mem_filter.mp (ht_mem r)).1).1
    have hsucc_eq := detPosFwd_succ d L K hd b hat (ht_lt_nS r) x
    have htr_bit := ht_bit r
    set e := edgeAt d L K hd ⟨tSeq r, ht_lt_nS r⟩
    set z := detPosFwd d L K hd b a (tSeq r) x
    have hz_mem : z = e.1 ∨ z = torTip e := by
      by_contra hnot; push Not at hnot
      rw [hsucc_eq] at hmv; unfold layerSwap at hmv; simp only [htr_bit, ↓reduceIte] at hmv
      exact hmv (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
    change incEdge d L z (if z = e.1 then (e.2, true) else (e.2, false)) = e
    rcases hz_mem with hz1 | hz2
    · rw [hz1]; simp only [ite_true, incEdge]
    · rw [hz2]; simp only [eq_false (torTip_ne hL e).symm, ite_false, incEdge, Bool.false_eq_true]
      refine Prod.ext (funext fun i => ?_) rfl
      unfold torTip; by_cases hi : i = e.2
      · subst hi; simp
      · simp [hi]
  have hlayer_eq : ∀ r : Fin A,
      (slices r).val * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val = tSeq r := by
    intro r
    rw [hedge_eq r]; unfold edgeAt slices
    simp only [Equiv.symm_apply_apply]
    have hdiv := Nat.div_add_mod (tSeq r) (nE d L)
    rw [mul_comm]; exact hdiv
  refine ⟨dirs, slices, fun r1 r2 hle => ?_, fun r1 r2 hEq => ?_, fun r => ?_⟩
  · change tSeq r1 / nE d L ≤ tSeq r2 / nE d L
    exact Nat.div_le_div_right (ht_strict.monotone hle)
  · have hval := congr_arg Fin.val hEq
    dsimp only at hval
    rw [hlayer_eq r1, hlayer_eq r2] at hval
    exact ht_strict.injective hval
  · have hfin : (⟨(slices r).val * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
        have hk := (slices r).isLt; have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
        unfold nS; nlinarith [nE_pos d L hd]⟩ :
        Fin (nS d L K)) = ⟨tSeq r, ht_lt_nS r⟩ := Fin.ext (hlayer_eq r)
    rw [hfin]; exact ht_bit r

/-- Backward escape implies an injective `A`-step lattice move sequence with active bits. -/
private lemma bwd_escape_extract_walk (hd : 0 < d) (hL : 2 ≤ L) {A : ℕ}
    (b : Fin (nS d L K) → Bool) {a b_end : ℕ} (hab : a ≤ b_end) (hb : b_end ≤ nS d L K)
    (x : Tor d L)
    (hesc : ∃ t ∈ Finset.Icc a b_end, detPosBwd d L K hd b t b_end x ∉ ballT d L x (A : ℝ)) :
    ∃ (dirs : Fin A → Fin d × Bool) (slicesRev : Fin A → Fin K),
      Monotone slicesRev ∧
      Function.Injective (fun r : Fin A =>
        (⟨(K - 1 - (slicesRev r).val) * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
          have hk : K - 1 - (slicesRev r).val < K := by have := (slicesRev r).isLt; omega
          have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
          unfold nS; nlinarith [nE_pos d L hd]⟩ :
          Fin (nS d L K))) ∧
      ∀ r : Fin A,
        b ⟨(K - 1 - (slicesRev r).val) * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
          have hk : K - 1 - (slicesRev r).val < K := by have := (slicesRev r).isLt; omega
          have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
          unfold nS; nlinarith [nE_pos d L hd]⟩ = true := by
  -- Parametrize backward steps by `s ∈ [0, b_end - a)` corresponding to layer `b_end - 1 - s`.
  let pos : ℕ → Tor d L := fun s => detPosBwd d L K hd b (b_end - s) b_end x
  let M : Finset ℕ := (Finset.range (b_end - a)).filter (fun s => pos (s + 1) ≠ pos s)
  have hpos_step : ∀ s, (hs : s < b_end - a) →
      pos (s + 1) = layerSwap d L K hd b ⟨b_end - 1 - s, by omega⟩ (pos s) := by
    intro s hs
    have h1 : b_end - (s + 1) = b_end - 1 - s := by omega
    have h2 : b_end - 1 - s + 1 = b_end - s := by omega
    dsimp only [pos]
    rw [h1, detPosBwd_pred d L K hd b (by omega) hb x, h2]
  have hdist_le : ∀ s ≤ b_end - a,
      rhoT (pos s) x ≤ (((Finset.range s).filter (fun r => pos (r + 1) ≠ pos r)).card : ℝ) := by
    intro s hs
    induction s with
    | zero => simp [pos, detPosBwd_self, rhoT_self]
    | succ m ih =>
      have hmlt : m < b_end - a := by omega
      rw [hpos_step m hmlt]
      have hstep := rhoT_layerSwap_le d L K hd b ⟨b_end - 1 - m, by omega⟩ x (pos m)
      have hrec := ih (Nat.le_of_succ_le hs)
      have hcard_eq : ((Finset.range (m + 1)).filter (fun r => pos (r + 1) ≠ pos r)).card =
          ((Finset.range m).filter (fun r => pos (r + 1) ≠ pos r)).card +
          (if pos (m + 1) ≠ pos m then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        have hnot : m ∉ (Finset.range m).filter (fun r => pos (r + 1) ≠ pos r) := by simp
        split_ifs with hm
        · rw [Finset.card_insert_of_notMem hnot]
        · rfl
      rw [hcard_eq, Nat.cast_add, hpos_step m hmlt]
      split_ifs at hstep ⊢ <;> push_cast <;> linarith
  have hA_le : A ≤ M.card := by
    rcases hesc with ⟨t, ht, hnotS⟩
    have hgt : (A : ℝ) < rhoT (detPosBwd d L K hd b t b_end x) x :=
      lt_of_not_ge fun h => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    set s := b_end - t
    have hs_le : s ≤ b_end - a := by have := (Finset.mem_Icc.mp ht).1; omega
    have hpos_s : pos s = detPosBwd d L K hd b t b_end x := by
      have : b_end - s = t := by have := (Finset.mem_Icc.mp ht).2; omega
      simp [pos, this]
    have h1 := hdist_le s hs_le; rw [hpos_s] at h1
    have hsub : (Finset.range s).filter (fun r => pos (r + 1) ≠ pos r) ⊆ M :=
      Finset.filter_subset_filter _ (Finset.range_mono hs_le)
    have h2 : (((Finset.range s).filter (fun r => pos (r + 1) ≠ pos r)).card : ℝ) ≤ (M.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hlt_nat : A < M.card := by exact_mod_cast (lt_of_lt_of_le hgt (h1.trans h2))
    omega
  let eM : Fin M.card ↪o ℕ := M.orderEmbOfFin rfl
  let sSeq : Fin A → ℕ := fun r => eM ⟨r.val, lt_of_lt_of_le r.isLt hA_le⟩
  let tSeq : Fin A → ℕ := fun r => b_end - 1 - sSeq r
  have hs_mem : ∀ r : Fin A, sSeq r ∈ M := fun r => Finset.orderEmbOfFin_mem M rfl _
  have hs_lt : ∀ r : Fin A, sSeq r < b_end - a := fun r =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hs_mem r)).1
  have ht_lt_nS : ∀ r : Fin A, tSeq r < nS d L K := fun r => by
    have := hs_lt r; dsimp only [tSeq]; omega
  have hs_strict : StrictMono sSeq := fun r1 r2 hlt => eM.strictMono (by exact hlt)
  have ht_anti : StrictAnti tSeq := fun r1 r2 hlt => by
    have h1 := hs_strict hlt; have h2 := hs_lt r2; dsimp only [tSeq]; omega
  have ht_bit : ∀ r : Fin A, b ⟨tSeq r, ht_lt_nS r⟩ = true := by
    intro r
    have hmv := (Finset.mem_filter.mp (hs_mem r)).2
    rw [hpos_step (sSeq r) (hs_lt r)] at hmv
    unfold layerSwap at hmv
    cases hbr : b ⟨tSeq r, ht_lt_nS r⟩
    · simp [tSeq, hbr] at hmv
    · rfl
  have hconst_between : ∀ u v : ℕ, u ≤ v → v ≤ b_end - a →
      (∀ s, u ≤ s → s < v → s ∉ M) → pos v = pos u := by
    intro u v huv hvb hno
    induction v with
    | zero => have hu0 : u = 0 := Nat.eq_zero_of_le_zero huv; subst hu0; rfl
    | succ m ih =>
      by_cases hEq : u = m + 1
      · subst hEq; rfl
      · have hle : u ≤ m := by omega
        have hm_not : m ∉ M := hno m hle (Nat.lt_succ_self m)
        have hfix : pos (m + 1) = pos m := by
          by_contra hne
          exact hm_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
        exact hfix.trans (ih hle (Nat.le_of_succ_le hvb) (fun s h1 h2 => hno s h1 (Nat.lt_succ_of_lt h2)))
  let dirs : Fin A → Fin d × Bool := fun r =>
    let e := edgeAt d L K hd ⟨tSeq r, ht_lt_nS r⟩
    if pos (sSeq r) = e.1 then (e.2, true) else (e.2, false)
  let slicesRev : Fin A → Fin K := fun r =>
    ⟨K - 1 - tSeq r / nE d L, by
      have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h0 => by
        have h1 := ht_lt_nS r; unfold nS at h1; simp [h0] at h1
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hK_pos Nat.one_pos)⟩
  have hwalk_eq : ∀ r : ℕ, (hr : r < A) → walkVertex d L x dirs r = pos (sSeq ⟨r, hr⟩) := by
    intro r
    induction r with
    | zero =>
      intro hr
      change x = pos (sSeq ⟨0, hr⟩)
      symm
      rw [show x = pos 0 from by simp [pos, detPosBwd_self]]
      refine hconst_between 0 (sSeq ⟨0, hr⟩) (Nat.zero_le _) (le_of_lt (hs_lt ⟨0, hr⟩)) fun s _ hs2 hm => ?_
      have hmem_range : s ∈ Set.range eM := by
        have h1 : Set.range eM = (M : Set ℕ) := Finset.range_orderEmbOfFin M rfl
        rwa [h1]
      rcases hmem_range with ⟨idx, hidx⟩
      have hle_e := eM.monotone (show (⟨0, lt_of_lt_of_le hr hA_le⟩ : Fin M.card) ≤ idx from Fin.mk_le_mk.mpr (Nat.zero_le _))
      change sSeq ⟨0, hr⟩ ≤ eM idx at hle_e
      rw [hidx] at hle_e; omega
    | succ r ih =>
      intro hr
      have hr' : r < A := Nat.lt_of_succ_lt hr
      have hstep_w : walkVertex d L x dirs (r + 1) = stepDir d L (pos (sSeq ⟨r, hr'⟩)) (dirs ⟨r, hr'⟩) := by
        simp only [walkVertex, hr', ↓reduceDIte, ih hr']
      have hmv := (Finset.mem_filter.mp (hs_mem ⟨r, hr'⟩)).2
      have hsucc_eq := hpos_step (sSeq ⟨r, hr'⟩) (hs_lt ⟨r, hr'⟩)
      have htr_bit := ht_bit ⟨r, hr'⟩
      set e := edgeAt d L K hd ⟨tSeq ⟨r, hr'⟩, ht_lt_nS ⟨r, hr'⟩⟩
      set z := pos (sSeq ⟨r, hr'⟩)
      have hz_mem : z = e.1 ∨ z = torTip e := by
        by_contra hnot; push Not at hnot
        rw [hsucc_eq] at hmv; unfold layerSwap at hmv
        have hbit' : b ⟨b_end - 1 - sSeq ⟨r, hr'⟩, by have := hs_lt ⟨r, hr'⟩; omega⟩ = true := htr_bit
        simp only [hbit', ↓reduceIte] at hmv
        exact hmv (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
      have hstep_eq : stepDir d L z (dirs ⟨r, hr'⟩) = pos (sSeq ⟨r, hr'⟩ + 1) := by
        rw [hsucc_eq]; unfold layerSwap
        have hbit' : b ⟨b_end - 1 - sSeq ⟨r, hr'⟩, by have := hs_lt ⟨r, hr'⟩; omega⟩ = true := htr_bit
        simp only [hbit', ↓reduceIte]
        change stepDir d L z (if z = e.1 then (e.2, true) else (e.2, false)) = Equiv.swap e.1 (torTip e) z
        rcases hz_mem with hz1 | hz2
        · rw [hz1]; simp [stepDir, torTip]
        · rw [hz2]; simp only [eq_false (torTip_ne hL e).symm, ite_false, stepDir, Bool.false_eq_true, Equiv.swap_apply_right]
          funext i; unfold torTip; by_cases hi : i = e.2
          · subst hi; simp
          · simp [hi]
      rw [hstep_w, hstep_eq]
      symm
      have hlt_s : sSeq ⟨r, hr'⟩ < sSeq ⟨r + 1, hr⟩ := hs_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      refine hconst_between (sSeq ⟨r, hr'⟩ + 1) (sSeq ⟨r + 1, hr⟩) (by omega)
        (le_of_lt (hs_lt ⟨r + 1, hr⟩)) fun s hs1 hs2 hm => ?_
      have hmem_range : s ∈ Set.range eM := by
        have h1 : Set.range eM = (M : Set ℕ) := Finset.range_orderEmbOfFin M rfl
        rwa [h1]
      rcases hmem_range with ⟨idx, hidx⟩
      have hgt1 : r < idx.val := by
        by_contra hle; push Not at hle
        have := eM.monotone (show idx ≤ ⟨r, lt_of_lt_of_le hr' hA_le⟩ from Fin.mk_le_mk.mpr (by omega))
        change eM idx ≤ sSeq ⟨r, hr'⟩ at this; omega
      have hlt2 : idx.val < r + 1 := by
        by_contra hge; push Not at hge
        have := eM.monotone (show (⟨r + 1, lt_of_lt_of_le hr hA_le⟩ : Fin M.card) ≤ idx from Fin.mk_le_mk.mpr (by omega))
        change sSeq ⟨r + 1, hr⟩ ≤ eM idx at this; omega
      omega
  have hedge_eq : ∀ r : Fin A, walkEdge d L x dirs r = edgeAt d L K hd ⟨tSeq r, ht_lt_nS r⟩ := by
    intro r
    unfold walkEdge; rw [hwalk_eq r.val r.isLt]
    have hmv := (Finset.mem_filter.mp (hs_mem r)).2
    have hsucc_eq := hpos_step (sSeq r) (hs_lt r)
    have htr_bit := ht_bit r
    set e := edgeAt d L K hd ⟨tSeq r, ht_lt_nS r⟩
    set z := pos (sSeq r)
    have hz_mem : z = e.1 ∨ z = torTip e := by
      by_contra hnot; push Not at hnot
      rw [hsucc_eq] at hmv; unfold layerSwap at hmv
      have hbit' : b ⟨b_end - 1 - sSeq r, by have := hs_lt r; omega⟩ = true := htr_bit
      simp only [hbit', ↓reduceIte] at hmv
      exact hmv (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
    change incEdge d L z (if z = e.1 then (e.2, true) else (e.2, false)) = e
    rcases hz_mem with hz1 | hz2
    · rw [hz1]; simp only [ite_true, incEdge]
    · rw [hz2]; simp only [eq_false (torTip_ne hL e).symm, ite_false, incEdge, Bool.false_eq_true]
      refine Prod.ext (funext fun i => ?_) rfl
      unfold torTip; by_cases hi : i = e.2
      · subst hi; simp
      · simp [hi]
  have hlayer_eq : ∀ r : Fin A,
      (K - 1 - (slicesRev r).val) * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val = tSeq r := by
    intro r
    rw [hedge_eq r]; unfold edgeAt slicesRev
    simp only [Equiv.symm_apply_apply]
    have hdiv_lt : tSeq r / nE d L < K := by
      have h1 := ht_lt_nS r; unfold nS at h1
      exact (Nat.div_lt_iff_lt_mul (nE_pos d L hd)).mpr h1
    have hsub : K - 1 - (K - 1 - tSeq r / nE d L) = tSeq r / nE d L :=
      Nat.sub_sub_self (Nat.le_sub_one_of_lt hdiv_lt)
    rw [hsub, mul_comm]; exact Nat.div_add_mod (tSeq r) (nE d L)
  refine ⟨dirs, slicesRev, fun r1 r2 hle => ?_, fun r1 r2 hEq => ?_, fun r => ?_⟩
  · change K - 1 - tSeq r1 / nE d L ≤ K - 1 - tSeq r2 / nE d L
    exact Nat.sub_le_sub_left (Nat.div_le_div_right (ht_anti.antitone hle)) (K - 1)
  · have hval := congr_arg Fin.val hEq; dsimp only at hval
    rw [hlayer_eq r1, hlayer_eq r2] at hval
    exact ht_anti.injective hval
  · have hfin : (⟨(K - 1 - (slicesRev r).val) * nE d L +
        ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
        have hk : K - 1 - (slicesRev r).val < K := by have := (slicesRev r).isLt; omega
        have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
        unfold nS; nlinarith [nE_pos d L hd]⟩ :
        Fin (nS d L K)) = ⟨tSeq r, ht_lt_nS r⟩ := Fin.ext (hlayer_eq r)
    rw [hfin]; exact ht_bit r

/-- Union bound helper for `escape_prob_bounds` over `(dirs, monotone slices)`. -/
private lemma escape_union_bound {A : ℕ} {β pE q C_kp c_kp : ℝ}
    (hβ : 1 ≤ β) (hC : 1 ≤ C_kp) (hA : C_kp * β ≤ (A : ℝ)) (hK : 2 * A ^ 2 ≤ K)
    (hp0 : 0 ≤ pE) (hp_ub : pE ≤ β / (K : ℝ)) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hKP : (4 * (d : ℝ) * β) ^ A / (Nat.factorial A : ℝ) ≤ Real.exp (-c_kp * β))
    (mkLayer : (Fin A → Fin d × Bool) → (Fin A → Fin K) → Fin A → Fin (nS d L K)) :
    let MonoS : Finset (Fin A → Fin K) := Finset.univ.filter (fun s => Monotone s)
    (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
      (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
        if (∃ dirs : Fin A → Fin d × Bool, ∃ s ∈ MonoS,
            Function.Injective (mkLayer dirs s) ∧
            ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true)
        then (1 : ℝ) else 0)) ≤
    2 * Real.exp (-c_kp * β) := by
  intro MonoS
  have hA_pos : 1 ≤ A := by
    have : (1 : ℝ) ≤ (A : ℝ) := by nlinarith
    exact_mod_cast this
  have hK_pos : 0 < K := by nlinarith
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hA_real_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
  have hp1 : pE ≤ 1 := by
    have h1 : β ≤ (A : ℝ) := by nlinarith
    have h2 : (A : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show A ≤ K by nlinarith)
    exact hp_ub.trans ((div_le_one hK_real_pos).mpr (h1.trans h2))
  have h2p_nn : 0 ≤ 2 * pE - pE ^ 2 := by nlinarith
  have hpow_fac : ((K + A : ℝ) / (K : ℝ)) ^ A ≤ 2 := by
    have h1 : (K + A : ℝ) / (K : ℝ) ≤ 1 + 1 / (2 * (A : ℝ)) := by
      have h2A : (2 : ℝ) * (A : ℝ) ^ 2 ≤ (K : ℝ) := by exact_mod_cast hK
      rw [div_le_iff₀ hK_real_pos]
      have hmul : (1 + 1 / (2 * (A : ℝ))) * (K : ℝ) = (K : ℝ) + (K : ℝ) / (2 * (A : ℝ)) := by ring
      rw [hmul]
      have hAK : (A : ℝ) ≤ (K : ℝ) / (2 * (A : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
    have h2 : (K + A : ℝ) / (K : ℝ) ≤ Real.exp (1 / (2 * (A : ℝ))) :=
      h1.trans (by linarith [Real.add_one_le_exp (1 / (2 * (A : ℝ)))])
    calc ((K + A : ℝ) / (K : ℝ)) ^ A
        ≤ (Real.exp (1 / (2 * (A : ℝ)))) ^ A := pow_le_pow_left₀ (by positivity) h2 A
      _ = Real.exp ((A : ℝ) * (1 / (2 * (A : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / 2) := by congr 1; field_simp [hA_real_pos.ne']
      _ ≤ 2 := by
          have := Real.exp_one_lt_d9
          have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
  have hmaster : (2 * (d : ℝ)) ^ A * (((K + A : ℝ) ^ A) / (Nat.factorial A : ℝ)) * (2 * pE - pE ^ 2) ^ A ≤
      2 * Real.exp (-c_kp * β) := by
    have hp2 : 2 * pE - pE ^ 2 ≤ 2 * (β / (K : ℝ)) := by nlinarith [sq_nonneg pE]
    have h4 : (4 * (d : ℝ) * β) ^ A = (2 * (d : ℝ)) ^ A * (2 * β) ^ A := by
      rw [← mul_pow]; congr 1; ring
    calc (2 * (d : ℝ)) ^ A * (((K + A : ℝ) ^ A) / (Nat.factorial A : ℝ)) * (2 * pE - pE ^ 2) ^ A
        ≤ (2 * (d : ℝ)) ^ A * (((K + A : ℝ) ^ A) / (Nat.factorial A : ℝ)) * (2 * (β / (K : ℝ))) ^ A :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2p_nn hp2 A) (by positivity)
      _ = ((K + A : ℝ) / (K : ℝ)) ^ A * ((4 * (d : ℝ) * β) ^ A / (Nat.factorial A : ℝ)) := by
          rw [h4, show (2 * (β / (K : ℝ))) = (2 * β) / (K : ℝ) by ring, div_pow, div_pow]
          field_simp [hK_real_pos.ne']
      _ ≤ 2 * Real.exp (-c_kp * β) :=
          mul_le_mul hpow_fac hKP (by positivity) zero_le_two
  have hdir_card : (Fintype.card (Fin A → Fin d × Bool) : ℝ) = (2 * (d : ℝ)) ^ A := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hedge_nn : ∀ ξ : Fin (nS d L K) → Bool, 0 ≤ edgeMass d L K pE ξ := fun ξ => by
    unfold edgeMass; exact Finset.prod_nonneg fun ℓ _ => by split_ifs <;> linarith
  have hpt : ∀ (ω : Cfg d L K) (ξ : Fin (nS d L K) → Bool),
      (if (∃ dirs : Fin A → Fin d × Bool, ∃ s ∈ MonoS,
          Function.Injective (mkLayer dirs s) ∧
          ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true)
      then (1 : ℝ) else 0) ≤
      ∑ dirs : Fin A → Fin d × Bool, ∑ s ∈ MonoS,
        if Function.Injective (mkLayer dirs s) ∧
            ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
        then (1 : ℝ) else 0 := by
    intro ω ξ
    by_cases hex : ∃ dirs : Fin A → Fin d × Bool, ∃ s ∈ MonoS,
        Function.Injective (mkLayer dirs s) ∧
        ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
    · simp only [eq_true hex, ite_true]
      rcases hex with ⟨d0, s0, hs0, hgood⟩
      calc (1 : ℝ)
          ≤ ∑ s ∈ MonoS, if Function.Injective (mkLayer d0 s) ∧
              ∀ r : Fin A, ω.1 (mkLayer d0 s r) = true ∨ ξ (mkLayer d0 s r) = true
            then (1 : ℝ) else 0 := by
            have := Finset.single_le_sum (f := fun s =>
              if Function.Injective (mkLayer d0 s) ∧
                ∀ r : Fin A, ω.1 (mkLayer d0 s r) = true ∨ ξ (mkLayer d0 s r) = true
              then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hs0
            simpa [hgood] using this
        _ ≤ ∑ dirs : Fin A → Fin d × Bool, ∑ s ∈ MonoS,
              if Function.Injective (mkLayer dirs s) ∧
                ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
              then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun dirs : Fin A → Fin d × Bool =>
              ∑ s ∈ MonoS, if Function.Injective (mkLayer dirs s) ∧
                ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
              then (1 : ℝ) else 0)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
              (Finset.mem_univ d0)
    · simp only [eq_false hex, ite_false]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
            if (∃ dirs : Fin A → Fin d × Bool, ∃ s ∈ MonoS,
                Function.Injective (mkLayer dirs s) ∧
                ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true)
            then (1 : ℝ) else 0))
      ≤ ∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
            ∑ dirs : Fin A → Fin d × Bool, ∑ s ∈ MonoS,
              if Function.Injective (mkLayer dirs s) ∧
                ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
              then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hpt ω ξ) (hedge_nn ξ))
          (hcfg_nn ω)
    _ = ∑ dirs : Fin A → Fin d × Bool, ∑ s ∈ MonoS,
          (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
            (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
              if Function.Injective (mkLayer dirs s) ∧
                ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
              then (1 : ℝ) else 0)) := by
        have hinner : ∀ ω : Cfg d L K,
            cfgMass d L K pE q ω *
              (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
                ∑ dirs : Fin A → Fin d × Bool, ∑ s ∈ MonoS,
                  if Function.Injective (mkLayer dirs s) ∧
                    ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
                  then (1 : ℝ) else 0) =
            ∑ dirs : Fin A → Fin d × Bool, ∑ s ∈ MonoS,
              cfgMass d L K pE q ω *
                (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
                  if Function.Injective (mkLayer dirs s) ∧
                    ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
                  then (1 : ℝ) else 0) := fun ω => by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun dirs _ => ?_
          rw [Finset.sum_comm]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun dirs _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ _dirs : Fin A → Fin d × Bool, ∑ _s ∈ MonoS, (2 * pE - pE ^ 2) ^ A := by
        refine Finset.sum_le_sum fun dirs _ => Finset.sum_le_sum fun s _ => ?_
        by_cases hinj : Function.Injective (mkLayer dirs s)
        · have heq : (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
              (∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
                if Function.Injective (mkLayer dirs s) ∧
                  ∀ r : Fin A, ω.1 (mkLayer dirs s r) = true ∨ ξ (mkLayer dirs s r) = true
                then (1 : ℝ) else 0)) = (2 * pE - pE ^ 2) ^ A := by
            rw [← prob_or_bits_eq d L K pE q (mkLayer dirs s) hinj]
            refine Finset.sum_congr rfl fun ω _ => congr_arg _ (Finset.sum_congr rfl fun ξ _ => ?_)
            simp [hinj]
          linarith
        · simp only [hinj, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          positivity
    _ = (2 * (d : ℝ)) ^ A * (MonoS.card : ℝ) * (2 * pE - pE ^ 2) ^ A := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hdir_card]; ring
    _ ≤ (2 * (d : ℝ)) ^ A * (((K + A : ℝ) ^ A) / (Nat.factorial A : ℝ)) * (2 * pE - pE ^ 2) ^ A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (card_monotone_fin_le K A) (by positivity))
          (by positivity)
    _ ≤ 2 * Real.exp (-c_kp * β) := hmaster

/-- **Exponential Escape Probability Bounds (Both Forward and Backward)**:
Invokes `TothKilledPropagation` Part 1 directly on the discrete switch network `Cfg d L K`! -/
theorem escape_prob_bounds (hd3 : 3 ≤ d) :
    ∃ C_kp c_kp : ℝ, 1 ≤ C_kp ∧ 0 < c_kp ∧
      ∀ (L K A : ℕ) [NeZero L] {β pE q : ℝ} (T : Finset (Tor d L)) (x : Tor d L)
        {a b_end : ℕ},
        2 ≤ L → 1 ≤ β → C_kp * β ≤ (A : ℝ) → 2 * A ^ 2 ≤ K →
        0 ≤ pE → pE ≤ β / (K : ℝ) → 0 ≤ q → q ≤ 1 →
        a ≤ b_end → b_end ≤ nS d L K →
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          (1 - ∑ y : Tor d L,
            killedFwd d L K (by omega) pE T ω (ballT d L x (A : ℝ)) a b_end (deltaT d L x) y)) ≤
          2 * Real.exp (-c_kp * β) ∧
        (∑ ω : Cfg d L K, cfgMass d L K pE q ω *
          (1 - ∑ y : Tor d L,
            killedBwd d L K (by omega) pE T ω (ballT d L x (A : ℝ)) a b_end (deltaT d L x) y)) ≤
          2 * Real.exp (-c_kp * β) := by
  obtain ⟨C_kp, c_kp, hC, hc, hKP⟩ := (Conjectures.EdgePublic.TothKilledPropagation d hd3).1
  refine ⟨C_kp, c_kp, hC, hc, ?_⟩
  intro L K A _ β pE q T x a b_end hL hβ hA hK hp0 hp_ub hq0 hq1 hab hb
  have hd : 0 < d := by omega
  have hA_pos : 1 ≤ A := by
    have : (1 : ℝ) ≤ (A : ℝ) := by nlinarith
    exact_mod_cast this
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hp1 : pE ≤ 1 := by
    have h1 : β ≤ (A : ℝ) := by nlinarith
    have h2 : (A : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show A ≤ K by nlinarith)
    exact hp_ub.trans ((div_le_one hK_real_pos).mpr (h1.trans h2))
  have hcfg_nn : ∀ ω : Cfg d L K, 0 ≤ cfgMass d L K pE q ω := cfgMass_nonneg d L K hp0 hp1 hq0 hq1
  have hedge_nn : ∀ ξ : Fin (nS d L K) → Bool, 0 ≤ edgeMass d L K pE ξ := fun ξ => by
    unfold edgeMass; exact Finset.prod_nonneg fun ℓ _ => by split_ifs <;> linarith
  let MonoS : Finset (Fin A → Fin K) := Finset.univ.filter (fun s => Monotone s)
  constructor
  · -- Forward escape bound:
    let mkFwd : (Fin A → Fin d × Bool) → (Fin A → Fin K) → Fin A → Fin (nS d L K) :=
      fun dirs s r => ⟨(s r).val * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
        have hk := (s r).isLt; have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
        unfold nS; nlinarith [nE_pos d L hd]⟩
    refine le_trans ?_ (escape_union_bound d L K hβ hC hA hK hp0 hp_ub hq0 hq1 (hKP β hβ A hA) mkFwd)
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
    have hsum_eq : 1 - ∑ y : Tor d L,
          killedFwd d L K hd pE T ω (ballT d L x (A : ℝ)) a b_end (deltaT d L x) y =
        ∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
          if (∃ t ∈ Finset.Icc a b_end,
            detPosFwd d L K hd (hybridBits d L K hd T ω ξ) a t x ∉ ballT d L x (A : ℝ))
          then (1 : ℝ) else 0 := by
      simp_rw [killedFwd_eq_sum_detKilledFwd d L K hd pE T ω (ballT d L x (A : ℝ)) hab hb (deltaT d L x)]
      rw [Finset.sum_comm]
      have hinner : ∀ ξ : Fin (nS d L K) → Bool,
          (∑ y : Tor d L, edgeMass d L K pE ξ *
            detKilledFwd d L K hd (ballT d L x (A : ℝ)) (hybridBits d L K hd T ω ξ) a b_end (deltaT d L x) y) =
          edgeMass d L K pE ξ *
            (if (∀ t ∈ Finset.Icc a b_end,
              detPosFwd d L K hd (hybridBits d L K hd T ω ξ) a t x ∈ ballT d L x (A : ℝ))
            then (1 : ℝ) else 0) := fun ξ => by
        rw [← Finset.mul_sum, detKilledFwd_deltaT d L K hd (ballT d L x (A : ℝ)) _ hab hb x]
        congr 1; split_ifs
        · unfold deltaT; simp
        · simp
      simp_rw [hinner]
      nth_rw 1 [← sum_edgeMass d L K pE]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hall : ∀ t ∈ Finset.Icc a b_end,
          detPosFwd d L K hd (hybridBits d L K hd T ω ξ) a t x ∈ ballT d L x (A : ℝ)
      · have hnot : ¬ ∃ t ∈ Finset.Icc a b_end,
            detPosFwd d L K hd (hybridBits d L K hd T ω ξ) a t x ∉ ballT d L x (A : ℝ) := by
          push Not; exact hall
        simp only [eq_true hall, eq_false hnot, ite_true, ite_false]; ring
      · have hex : ∃ t ∈ Finset.Icc a b_end,
            detPosFwd d L K hd (hybridBits d L K hd T ω ξ) a t x ∉ ballT d L x (A : ℝ) := by
          by_contra hn; push Not at hn; exact hall hn
        simp only [eq_false hall, eq_true hex, ite_false, ite_true]; ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (hedge_nn ξ)
    by_cases hesc : ∃ t ∈ Finset.Icc a b_end,
        detPosFwd d L K hd (hybridBits d L K hd T ω ξ) a t x ∉ ballT d L x (A : ℝ)
    · rcases fwd_escape_extract_walk d L K hd hL (hybridBits d L K hd T ω ξ) hab hb x hesc with
        ⟨dirs, s, hmono, hinj, hbits⟩
      have hex2 : ∃ dirs : Fin A → Fin d × Bool, ∃ s ∈ Finset.univ.filter (fun s : Fin A → Fin K => Monotone s),
          Function.Injective (mkFwd dirs s) ∧
          ∀ r : Fin A, ω.1 (mkFwd dirs s r) = true ∨ ξ (mkFwd dirs s r) = true := by
        refine ⟨dirs, s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono⟩, hinj, fun r => ?_⟩
        have hb' : hybridBits d L K hd T ω ξ (mkFwd dirs s r) = true := hbits r
        unfold hybridBits at hb'
        by_cases hexp : isExposedEdge d L K hd T ω (mkFwd dirs s r)
        · left; simpa only [eq_true hexp, ite_true] using hb'
        · right; simpa only [eq_false hexp, ite_false] using hb'
      simp only [eq_true hesc, eq_true hex2, ite_true]; exact le_rfl
    · simp only [eq_false hesc, ite_false]
      split_ifs <;> norm_num
  · -- Backward escape bound:
    let mkBwd : (Fin A → Fin d × Bool) → (Fin A → Fin K) → Fin A → Fin (nS d L K) :=
      fun dirs s r => ⟨(K - 1 - (s r).val) * nE d L + ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).val, by
        have hk : K - 1 - (s r).val < K := by have := (s r).isLt; omega
        have he := ((torEdgeEquiv d L).symm (walkEdge d L x dirs r)).isLt
        unfold nS; nlinarith [nE_pos d L hd]⟩
    refine le_trans ?_ (escape_union_bound d L K hβ hC hA hK hp0 hp_ub hq0 hq1 (hKP β hβ A hA) mkBwd)
    refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hcfg_nn ω)
    have hsum_eq : 1 - ∑ y : Tor d L,
          killedBwd d L K hd pE T ω (ballT d L x (A : ℝ)) a b_end (deltaT d L x) y =
        ∑ ξ : Fin (nS d L K) → Bool, edgeMass d L K pE ξ *
          if (∃ t ∈ Finset.Icc a b_end,
            detPosBwd d L K hd (hybridBits d L K hd T ω ξ) t b_end x ∉ ballT d L x (A : ℝ))
          then (1 : ℝ) else 0 := by
      simp_rw [killedBwd_eq_sum_detKilledBwd d L K hd pE T ω (ballT d L x (A : ℝ)) hab hb (deltaT d L x)]
      rw [Finset.sum_comm]
      have hinner : ∀ ξ : Fin (nS d L K) → Bool,
          (∑ y : Tor d L, edgeMass d L K pE ξ *
            detKilledBwd d L K hd (ballT d L x (A : ℝ)) (hybridBits d L K hd T ω ξ) a b_end (deltaT d L x) y) =
          edgeMass d L K pE ξ *
            (if (∀ t ∈ Finset.Icc a b_end,
              detPosBwd d L K hd (hybridBits d L K hd T ω ξ) t b_end x ∈ ballT d L x (A : ℝ))
            then (1 : ℝ) else 0) := fun ξ => by
        rw [← Finset.mul_sum, detKilledBwd_deltaT d L K hd (ballT d L x (A : ℝ)) _ hab hb x]
        congr 1; split_ifs
        · unfold deltaT; simp
        · simp
      simp_rw [hinner]
      nth_rw 1 [← sum_edgeMass d L K pE]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hall : ∀ t ∈ Finset.Icc a b_end,
          detPosBwd d L K hd (hybridBits d L K hd T ω ξ) t b_end x ∈ ballT d L x (A : ℝ)
      · have hnot : ¬ ∃ t ∈ Finset.Icc a b_end,
            detPosBwd d L K hd (hybridBits d L K hd T ω ξ) t b_end x ∉ ballT d L x (A : ℝ) := by
          push Not; exact hall
        simp only [eq_true hall, eq_false hnot, ite_true, ite_false]; ring
      · have hex : ∃ t ∈ Finset.Icc a b_end,
            detPosBwd d L K hd (hybridBits d L K hd T ω ξ) t b_end x ∉ ballT d L x (A : ℝ) := by
          by_contra hn; push Not at hn; exact hall hn
        simp only [eq_false hall, eq_true hex, ite_false, ite_true]; ring
    rw [hsum_eq]
    refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (hedge_nn ξ)
    by_cases hesc : ∃ t ∈ Finset.Icc a b_end,
        detPosBwd d L K hd (hybridBits d L K hd T ω ξ) t b_end x ∉ ballT d L x (A : ℝ)
    · rcases bwd_escape_extract_walk d L K hd hL (hybridBits d L K hd T ω ξ) hab hb x hesc with
        ⟨dirs, s, hmono, hinj, hbits⟩
      have hex2 : ∃ dirs : Fin A → Fin d × Bool, ∃ s ∈ Finset.univ.filter (fun s : Fin A → Fin K => Monotone s),
          Function.Injective (mkBwd dirs s) ∧
          ∀ r : Fin A, ω.1 (mkBwd dirs s r) = true ∨ ξ (mkBwd dirs s r) = true := by
        refine ⟨dirs, s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono⟩, hinj, fun r => ?_⟩
        have hb' : hybridBits d L K hd T ω ξ (mkBwd dirs s r) = true := hbits r
        unfold hybridBits at hb'
        by_cases hexp : isExposedEdge d L K hd T ω (mkBwd dirs s r)
        · left; simpa only [eq_true hexp, ite_true] using hb'
        · right; simpa only [eq_false hexp, ite_false] using hb'
      simp only [eq_true hesc, eq_true hex2, ite_true]; exact le_rfl
    · simp only [eq_false hesc, ite_false]
      split_ifs <;> norm_num

end DiscreteEscape

end TothCapstone

end
