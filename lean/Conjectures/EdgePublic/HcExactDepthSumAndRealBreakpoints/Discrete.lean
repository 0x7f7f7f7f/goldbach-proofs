import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Base

noncomputable section
open Finset
open scoped Classical
namespace Depth

private lemma eq_lt {x y : ℕ} (h : ∀ a, a < x ↔ a < y) : x = y := by
  have := h x
  have := h y
  omega

private lemma sumL (N : ℕ) (f : ℕ → ℤ) :
    ((List.range N).map f).sum = ∑ t ∈ range N, f t := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]

private lemma telescope (p N : ℕ) (hp : 0 < p) (F : ℕ → ℤ)
    (hz : ∀ d, N < d → F d = 0) :
    (∑ t ∈ range N, if p ∣ t+1 then 0 else F (t+1)) =
      ∑ t ∈ range N, (F (t+1) - F ((t+1)*p)) := by
  have hmul : (∑ t ∈ range N, F ((t+1)*p)) =
      ∑ t ∈ range N with p ∣ t+1, F (t+1) := by
    calc
      _ = ∑ t ∈ range N with (t+1)*p ≤ N, F ((t+1)*p) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro t ht h
        exact hz _ (lt_of_not_ge fun he => h (mem_filter.mpr ⟨ht, he⟩))
      _ = _ := by
        apply sum_bij (fun t _ => (t+1)*p - 1)
        · intro t ht
          have h := (mem_filter.mp ht).2
          have hpos : 0 < (t+1)*p := by positivity
          rw [mem_filter, mem_range, Nat.sub_add_cancel hpos]
          exact ⟨by omega, dvd_mul_left _ _⟩
        · intro a _ b _ h
          have ha : 0 < (a+1)*p := by positivity
          have hb : 0 < (b+1)*p := by positivity
          exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hp (by omega : (a+1)*p = (b+1)*p))
        · intro b hb
          obtain ⟨hb', hd⟩ := mem_filter.mp hb
          have hbN := mem_range.mp hb'
          obtain ⟨a, ha⟩ := hd
          rw [mul_comm] at ha
          have hpos : 0 < a := Nat.pos_of_ne_zero (by intro he; simp [he] at ha)
          have hle := Nat.le_mul_of_pos_right a hp
          refine ⟨a-1, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩ <;>
            rw [Nat.sub_add_cancel hpos, ← ha] <;> omega
        · intro t _
          rw [Nat.sub_add_cancel (by positivity : 0 < (t+1)*p)]
  rw [sum_sub_distrib, hmul, sum_ite, sum_const_zero, zero_add, eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

private lemma capped (p K n d k : ℕ) (h : ∀ a, a < k ↔ d*p^a < n) :
    ((List.range K).filter (fun a => decide (d*p^a < n))).length = min k K := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have he : ((List.range K).filter (fun a => decide (d*p^a < n))).toFinset =
      range (min k K) := by
    ext a
    simp [← h, lt_min_iff, and_comm]
  rw [he, card_range]

private lemma events (N n b : ℕ) (hn : n ≤ N) (hb : 0 < b) :
    (∑ t ∈ range N, if (t+1)*b < n then (1 : ℤ) else 0) = ↑((n-1)/b) := by
  have he : ((range N).filter (fun t => (t+1)*b < n)) = range ((n-1)/b) := by
    ext t
    rw [mem_filter, mem_range, mem_range]
    change _ ↔ t+1 ≤ (n-1)/b
    rw [Nat.le_div_iff_mul_le hb]
    have := Nat.le_mul_of_pos_right (t+1) hb
    omega
  rw [sum_boole, he, card_range]

private lemma lowerTel {r p N : ℕ} (hp : 0 < p)
    (M : (Fin r → ℕ) → ℤ) (k : ℕ → Fin r → ℕ)
    (i : Fin r) (n e : ℕ) (hn : n ≤ N)
    (hk : ∀ d, 0 < d → ∀ a, a < k d i ↔ d*p^a < n)
    (hs : ∀ d, 0 < d → k (d*p) i = k d i - 1)
    (hl : ∀ x, ((x i - e : ℕ) : ℤ) ≤ M x) :
    (↑((n-1)/p^e) : ℤ) ≤ ∑ t ∈ range N, if p ∣ t+1 then 0 else M (k (t+1)) := by
  let F (d : ℕ) : ℤ := ↑(k d i - e : ℕ)
  have hz (d : ℕ) (hd : N < d) : F d = 0 := by
    have h := hk d (by omega) 0
    simp only [pow_zero, mul_one] at h
    unfold F
    omega
  have hstep (d : ℕ) (hd : 0 < d) :
      (if d*p^e < n then (1 : ℤ) else 0) = F d - F (d*p) := by
    unfold F
    rw [hs d hd]
    have := hk d hd e
    split <;> omega
  rw [← events N n (p^e) hn (pow_pos hp _)]
  calc
    _ = ∑ t ∈ range N, (F (t+1) - F ((t+1)*p)) :=
      sum_congr rfl fun t _ => hstep _ (Nat.succ_pos t)
    _ ≤ _ := by
      rw [← telescope p N hp F hz]
      apply sum_le_sum
      intro t _
      split
      · exact le_rfl
      · exact hl _

theorem discrete : ∀ (r p K : Nat) (hp : 2 ≤ p), 0 < K →
    ∀ (M : (Fin r → Nat) → Int) (e : Fin r → Nat),
    M (fun _ => 0) = 0 →
    (∀ x i, ((x i - e i : Nat) : Int) ≤ M x) →
    (∀ x : Fin r → Nat, M x - M (fun i => x i - 1) =
      M (fun i => min (x i) K) - M (fun i => min (x i) K - 1)) →
    let k := fun (n : Fin r → Nat) (d : Nat) (i : Fin r) =>
      if hd : 0 < d then Nat.find (show ∃ a : Nat, n i ≤ d * p ^ a from
        ⟨n i, (Nat.le_of_lt Nat.lt_two_pow_self).trans
          ((Nat.pow_le_pow_left hp (n i)).trans (Nat.le_mul_of_pos_left _ hd))⟩)
      else 0
    let W := fun (n : Fin r → Nat) =>
      ((List.range (Finset.univ.sup n)).map (fun t =>
        if p ∣ t+1 then 0 else M (k n (t+1)))).sum
    let m := fun x : Fin r → Nat => M x - M (fun i => x i - 1)
    let V := fun n : Fin r → Nat =>
      ((List.range (Finset.univ.sup n)).map (fun t => m (fun i =>
       ((List.range K).filter (fun a => decide ((t+1) * p^a < n i))).length))).sum
    (∀ n d, 0 < d → ∀ i a, (a < k n d i ↔ d * p ^ a < n i)) ∧
    (∀ n : Fin r → Nat, ∀ d : Nat,
       Finset.univ.sup n < d → M (k n d) = 0 ∧
       m (fun i => ((List.range K).filter (fun a => decide (d * p^a < n i))).length) = 0) ∧
    (∀ n, W n = V n) ∧
    (∀ n, W n = W (fun i => max 1 (n i))) ∧
    (∀ n i, (((n i - 1) / p^(e i) : Nat) : Int) ≤ W n) := by
  intro r p K hp _ M e hzero hl hc k W m V
  have hp0 : 0 < p := by omega
  have ht (n : Fin r → ℕ) (d : ℕ) (hd : 0 < d) (i : Fin r) (a : ℕ) :
      a < k n d i ↔ d * p ^ a < n i := by
    unfold k
    rw [dite_eq_left hd, Nat.lt_find_iff]
    constructor
    · intro h
      exact lt_of_not_ge (h a le_rfl)
    · intro h b hb
      exact not_le.mpr ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right hp0 hb)).trans_lt h)
  have hs (n : Fin r → ℕ) (d : ℕ) (hd : 0 < d) :
      k n (d*p) = fun i => k n d i - 1 := by
    funext i
    apply eq_lt
    intro a
    rw [Nat.lt_sub_iff_add_lt, ht n d hd, ht n _ (Nat.mul_pos hd hp0), pow_succ',
      mul_assoc]
  have hh (n : Fin r → ℕ) (d : ℕ) (hd : 0 < d) :
      m (fun i => ((List.range K).filter (fun a => decide (d*p^a < n i))).length) =
        M (k n d) - M (k n (d*p)) := by
    have he : (fun i => ((List.range K).filter (fun a => decide (d*p^a < n i))).length) =
        fun i => min (k n d i) K := by
      funext i
      exact capped p K _ _ _ (ht n d hd i)
    rw [he, hs n d hd]
    exact (hc _).symm
  have hz (n : Fin r → ℕ) (d : ℕ) (hd : univ.sup n < d) : M (k n d) = 0 := by
    have he : k n d = fun _ => 0 := by
      funext i
      have hi : n i < d := (le_sup (f := n) (mem_univ i)).trans_lt hd
      have h := ht n d (by omega) i 0
      simp only [pow_zero, mul_one] at h
      omega
    rw [he, hzero]
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · intro n d hd
    refine ⟨hz n d hd, ?_⟩
    rw [hh n d (by omega), hz n d hd, hz n _ (hd.trans_le (Nat.le_mul_of_pos_right _ hp0)),
      sub_zero]
  · intro n
    unfold W V
    rw [sumL, sumL, telescope p _ hp0 (fun d => M (k n d)) (hz n)]
    exact sum_congr rfl fun t _ => (hh n _ (Nat.succ_pos t)).symm
  · intro n
    let z := fun i => max 1 (n i)
    have he (t : ℕ) : k z (t+1) = k n (t+1) := by
      funext i
      apply eq_lt
      intro a
      rw [ht z _ (Nat.succ_pos t), ht n _ (Nat.succ_pos t)]
      have hpw : 0 < (t+1)*p^a := by positivity
      exact lt_max_iff.trans (or_iff_right (not_lt.mpr hpw))
    change W n = W z
    unfold W
    rw [sumL, sumL]
    simp only [he]
    have hle : univ.sup n ≤ univ.sup z :=
      Finset.sup_le fun i hi => (le_max_right 1 (n i)).trans (le_sup (f := z) hi)
    apply sum_subset (range_mono hle)
    intro t _ ht'
    rw [mem_range] at ht'
    simp [hz n (t+1) (by omega)]
  · intro n i
    unfold W
    rw [sumL]
    exact lowerTel hp0 M (k n) i (n i) (e i) (le_sup (f := n) (mem_univ i))
      (fun d hd => ht n d hd i) (fun d hd => congrFun (hs n d hd) i) (fun x => hl x i)

end Depth
end
