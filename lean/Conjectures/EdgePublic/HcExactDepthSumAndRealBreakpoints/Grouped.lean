import Conjectures.EdgePublic.HcExactDepthSumAndRealBreakpoints.Base

noncomputable section
open Finset
open scoped Classical
namespace Depth

private theorem quotient_piece (z L b : ℕ) (hz : 1 ≤ z) (hb : 0 < b) (hd : b ∣ L) :
    (z - 1) / b + (if z % L = 0 then 1 else 0) =
      z / L * (L / b) + (z % L - 1) / b := by
  have he : b * (z / L * (L / b)) + z % L = z := by
    rw [mul_left_comm, Nat.mul_div_cancel' hd, mul_comm, Nat.div_add_mod]
  split
  · rename_i h
    rw [h, add_zero] at he
    rw [h]
    simp only [Nat.zero_sub, Nat.zero_div, add_zero]
    generalize z / L * (L / b) = w at *
    cases w with
    | zero => simp at he; omega
    | succ w =>
      rw [Nat.mul_succ] at he
      have eq : (z - 1) / b = w := Nat.div_eq_of_lt_le
        (by rw [mul_comm]; omega) (by rw [mul_comm, Nat.mul_succ]; omega)
      rw [eq]
  · rename_i h
    rw [add_zero, ← Nat.mul_add_div hb, show b * (z / L * (L / b)) +
        (z % L - 1) = z - 1 by omega]

private theorem depth_card (p K n d : ℕ) (hp : 2 ≤ p) (hd : 0 < d) :
    ((List.range K).filter (fun a => decide (d * p^a < n))).length =
      (univ.filter (fun a : Fin K => d ≤ (max 1 n - 1) / p^a.val)).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range]
  symm
  have aux (a : ℕ) : d ≤ (max 1 n - 1) / p^a ↔ d * p^a < n := by
    have hpow : 0 < p^a := by positivity
    rw [Nat.le_div_iff_mul_le hpow]
    have : 0 < d * p^a := by positivity
    omega
  apply card_bij (fun a _ => a.val)
  · intro a ha
    exact mem_filter.mpr ⟨mem_range.mpr a.isLt, decide_eq_true
      ((aux _).mp (mem_filter.mp ha).2)⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro a ha
    obtain ⟨hak, han⟩ := mem_filter.mp ha
    exact ⟨⟨a, mem_range.mp hak⟩, mem_filter.mpr ⟨mem_univ _, (aux a).mpr
      (of_decide_eq_true han)⟩, rfl⟩

private theorem layer_sum (N : ℕ) (S : Finset ℕ) (hS : ∀ t ∈ S, t ≤ N)
    (F : ℕ → ℤ) (hzero : ∀ x, (∀ t ∈ S, t ≤ x) → F (x+1) = 0)
    (hconst : ∀ x t, t ∈ S → x < t → (∀ s ∈ S, x < s → t ≤ s) → F (x+1) = F t) :
    ∑ x ∈ range N, F (x+1) =
    ∑ t ∈ S, ((t - (S.filter (fun s => s < t)).sup id : ℕ) : ℤ) * F t := by
  let P := fun t => (S.filter (fun s => s < t)).sup id
  have prev_le {s t} (hs : s ∈ S) (hlt : s < t) : s ≤ P t :=
    Finset.le_sup (f := id) (mem_filter.mpr ⟨hs, hlt⟩)
  calc
    _ = ∑ x ∈ range N, ∑ t ∈ S, if P t ≤ x ∧ x < t then F t else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : (S.filter (fun t => x < t)).Nonempty
      · let t := (S.filter (fun t => x < t)).min' hx
        obtain ⟨ht, hxt⟩ := mem_filter.mp (min'_mem _ hx)
        have hmin : ∀ s ∈ S, x < s → t ≤ s := fun s hs hxs =>
          min'_le _ _ (mem_filter.mpr ⟨hs, hxs⟩)
        have hprev : P t ≤ x := by
          apply Finset.sup_le
          intro s hs
          obtain ⟨hs, hst⟩ := mem_filter.mp hs
          exact le_of_not_gt fun h => (not_le.mpr hst) (hmin s hs h)
        rw [sum_eq_single_of_mem t ht, ite_eq_left ⟨hprev, hxt⟩]
        · exact hconst x t ht hxt hmin
        · intro s hs hst
          apply ite_eq_right
          rintro ⟨hpx, hxs⟩
          exact (not_le.mpr hxt) ((prev_le ht ((hmin s hs hxs).lt_of_ne
            (Ne.symm hst))).trans hpx)
      · have hend : ∀ s ∈ S, s ≤ x := fun s hs => le_of_not_gt fun h =>
          hx ⟨s, mem_filter.mpr ⟨hs, h⟩⟩
        rw [hzero x hend]
        exact (sum_eq_zero fun t ht => ite_eq_right fun h => (not_lt.mpr (hend t ht)) h.2).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => ?_
      have heq : (range N).filter (fun x => P t ≤ x ∧ x < t) = Ico (P t) t := by
        ext x
        simp only [mem_filter, mem_range, mem_Ico]
        exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h.2 (hS t ht), h⟩⟩
      rw [← sum_filter, heq, sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem grouped (r p K : ℕ) (hp : 2 ≤ p) (hK : 0 < K)
    (m : (Fin r → ℕ) → ℤ) (hm : m (fun _ => 0) = 0) :
    let V := fun n : Fin r → Nat =>
      ((List.range (Finset.univ.sup n)).map (fun t => m (fun i =>
       ((List.range K).filter (fun a => decide ((t+1) * p^a < n i))).length))).sum
    (∀ n : Fin r → Nat,
      let L := p^(K-1)
      let z := fun i => max 1 (n i)
      let Y := fun i (a : Fin K) => (z i - 1) / p^a.val
      let S := (Finset.univ : Finset (Fin r × Fin K)).image (fun u => Y u.1 u.2)
      let prev := fun t => (S.filter (fun s => s < t)).sup id
      (∀ i (a : Fin K), Y i a + (if z i % L = 0 then 1 else 0) =
          (z i / L) * (L / p^a.val) + (z i % L - 1) / p^a.val) ∧
      V n = ∑ t ∈ S, ((t - prev t : Nat) : Int) *
        m (fun i => (Finset.univ.filter (fun a : Fin K => t ≤ Y i a)).card)) := by
  intro V n L z Y S prev
  have hp0 : 0 < p := by omega
  have hmem (i : Fin r) (a : Fin K) : Y i a ∈ S :=
    mem_image.mpr ⟨(i,a), mem_univ _, rfl⟩
  constructor
  · intro i a
    exact quotient_piece (z i) L (p^a.val) (le_max_left _ _)
      (pow_pos hp0 _) (pow_dvd_pow p (by omega : a.val ≤ K - 1))
  let F := fun t => m (fun i => (univ.filter (fun a : Fin K => t ≤ Y i a)).card)
  have hS : ∀ t ∈ S, t ≤ univ.sup n := by
    intro t ht
    obtain ⟨⟨i,a⟩, _, rfl⟩ := mem_image.mp ht
    change Y i a ≤ _
    exact (Nat.div_le_self _ _).trans (le_trans (show z i - 1 ≤ n i by
      dsimp [z]; omega) (Finset.le_sup (f := n) (mem_univ i)))
  trans ∑ x ∈ range (univ.sup n), F (x+1)
  · unfold V
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine sum_congr rfl fun x _ => ?_
    exact congrArg m (funext fun i => depth_card p K (n i) (x+1) hp (by omega))
  apply layer_sum _ S hS F
  · intro x hx
    unfold F
    rw [← hm]
    apply congrArg m
    funext i
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a _ =>
      not_le.mpr (Nat.lt_succ_of_le (hx _ (hmem i a))))
  · intro x t _ hxt hmin
    apply congrArg m
    funext i
    apply congrArg Finset.card
    exact filter_congr fun a _ => ⟨fun h => hmin _ (hmem i a) h,
      fun h => Nat.le_trans hxt h⟩

end Depth
