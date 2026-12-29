import Conjectures.TriangleLogSaving.Dg03.VdC.Spacing

/-!
Eliminate one bounded factor at a time. The two copies of each remaining
factor are grouped together, keeping the same direction of invariance.
-/

namespace Dg03.VdC
noncomputable section
open Finset

variable {N : ℕ} {ν : ℤ → ℝ} {S : Finset Point} {B : Finset ℤ}

def Admissible (N : ℕ) (g : Point → ℝ) : Prop :=
  (∀ z, |g z| ≤ 1) ∧ ∃ d : Point, Direction N d ∧ ∀ z k, g (z - move d k) = g z

lemma Admissible.pair {g : Point → ℝ} (hg : Admissible N g) (v : Point) :
    Admissible N (fun z => g z * g (z + v)) := by
  obtain ⟨hb, d, hd, hinv⟩ := hg
  constructor
  · intro z
    rw [abs_mul]
    exact (mul_le_mul (hb z) (hb (z + v)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · refine ⟨d, hd, fun z k => ?_⟩
    simp only [sub_add_eq_add_sub, hinv]

variable {ι : Type} {s : Finset ι} {f : ι → Point → ℝ}

def body (ν : ℤ → ℝ) (B : Finset ℤ) (s : Finset ι) (f : ι → Point → ℝ) (z : Point) : ℝ :=
  centered ν B z.1 * ∏ i ∈ s, f i z

private lemma body_pair (hs : Small N B) {v : Point}
    (ht : 2 * (scale N : ℤ)^B.card < |v.1|) (ν : ℤ → ℝ)
    (s : Finset ι) (f : ι → Point → ℝ) (z : Point) :
    body ν (joined B v.1) s (fun i y => f i y * f i (y + v)) z =
      body ν B s f z * body ν B s f (z + v) := by
  simp only [body, joined_eval hs ht, prod_mul_distrib, Prod.fst_add]
  ring

private lemma body_size (h : Large N) (hν : Flat N ν) (hf : ∀ i ∈ s, Admissible N (f i))
    (B : Finset ℤ) (z : Point) : |body ν B s f z| ≤ (L N : ℝ)^(3*B.card) := by
  have h1 : 1 ≤ (L N : ℝ)^3 := one_le_pow₀ h.one
  have hc : |centered ν B z.1| ≤ (L N : ℝ)^(3*B.card) := by
    rw [centered, abs_prod, pow_mul, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
    intro b _
    have := hν.1 (z.1 + b)
    exact abs_le.mpr (by constructor <;> linarith)
  have hr : |∏ i ∈ s, f i z| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => (hf i hi).1 _)
  rw [body, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans hc

private lemma diag_bound (h : Large N) (hν : Flat N ν) (hs : Box N S)
    (hf : ∀ i ∈ s, Admissible N (f i)) (B : Finset ℤ) :
    (∑ z ∈ S, body ν B s f z ^ 2) ≤ diagonal N B.card := by
  calc
    _ ≤ ∑ _ ∈ S, ((L N : ℝ)^(3*B.card))^2 := by
      refine sum_le_sum fun z _ => sq_le_sq.mpr ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ (L N : ℝ)^(3*B.card))]
      exact body_size h hν hf B z
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← pow_mul,
        show 3*B.card*2 = 6*B.card by ring, diagonal]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs.card) (by positivity)

private lemma split_size {m k r : ℕ} (hm : m * 2^(k+1) ≤ r) (hm' : 0 < m) :
    1 ≤ m ∧ m ≤ r ∧ 2*m ≤ r ∧ (2*m)*2^k ≤ r := by
  have hd : (2*m)*2^k ≤ r := by
    rw [pow_succ] at hm
    rw [show (2*m)*2^k = m * (2^k*2) by ring]
    exact hm
  have ht : 2*m ≤ r :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^k)).trans hd
  exact ⟨hm', by omega, ht, hd⟩

set_option maxHeartbeats 800000 in
theorem differencing (h : Large N) (hν : Flat N ν) (s : Finset ι)
    (f : ι → Point → ℝ) (hf : ∀ i ∈ s, Admissible N (f i))
    (S : Finset Point) (hs : Box N S) (B : Finset ℤ)
    (hb : B.Nonempty) (hB : Small N B) (hr : B.card * 2 ^ s.card ≤ R N ^ 3) :
    |∑ z ∈ S, body ν B s f z| ≤ bound N B.card := by
  classical
  induction s using Finset.induction_on generalizing f S B with
  | empty =>
      simp only [card_empty, pow_zero, mul_one] at hr
      simpa only [body, prod_empty, mul_one] using box_base h hν hs hb hr hB
  | @insert i s hi ih =>
      rw [card_insert_of_notMem hi] at hr
      obtain ⟨hm, hm', ht, hr'⟩ := split_size hr (card_pos.mpr hb)
      have hf' : ∀ j ∈ s, Admissible N (f j) :=
        fun j hj => hf j (mem_insert_of_mem hj)
      obtain ⟨hbnd, d, hd, hinv⟩ := hf i (mem_insert_self _ _)
      let v := step N B.card d
      have hstep : ∀ a < trials N, ∀ b < trials N, a ≠ b →
          (∑ z ∈ overlap S (v a - v b),
            body ν B s f z * body ν B s f (z + (v a - v b))) ≤ bound N (2*B.card) := by
        intro a ha b hb' hab
        let w := v a - v b
        have hfar : 2 * (scale N : ℤ)^B.card < |w.1| := step_far h _ hd hab
        have hnear : (scale N : ℤ)^B.card + |w.1| ≤ (scale N : ℤ)^(2*B.card) :=
          step_close h hm hd ha hb'
        have hne : (joined B w.1).Nonempty := hb.mono subset_union_left
        have hsize : (joined B w.1).card * 2^s.card ≤ R N ^ 3 := by
          rw [joined_card hB hfar]
          exact hr'
        have hrec := ih (fun j z => f j z * f j (z+w))
          (fun j hj => (hf' j hj).pair w) _ (hs.preserved w) _ hne
          (joined_small hB hfar hnear) hsize
        rw [joined_card hB hfar] at hrec
        simp_rw [body_pair hB hfar] at hrec
        exact (le_abs_self _).trans hrec
      have hcs := shiftCS v (step_inside h hm ht hd hs) (f i) (body ν B s f)
        hbnd (fun a _ z => hinv z _) (bound_nonneg N (2*B.card))
        (diag_bound h hν hs hf' B) hstep
      rw [card_outer] at hcs
      have he (z : Point) : body ν B (insert i s) f z = f i z * body ν B s f z := by
        rw [body, prod_insert hi, body, mul_left_comm]
      simp_rw [he]
      exact h.finish hm' hcs

end
end Dg03.VdC
