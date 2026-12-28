import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace RootPair

-- Counting and floor approximation adapted from allezgavin (PCount and Positive).

private def depthP (p d n : ℕ) : ℕ :=
  ((List.range n).filter (fun a => decide ((d+1) * p^a < n))).length

private lemma mem_depth {p : ℕ} (hp : p.Prime) (d n a : ℕ) :
    a < depthP p d n ↔ (d+1) * p^a < n := by
  have hcard : depthP p d n = #((range n).filter fun b => (d+1)*p^b < n) := by
    unfold depthP
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    simp [List.toFinset_filter, List.toFinset_range]
  rw [hcard]
  constructor
  · intro h
    by_contra! hn
    have hsub : ((range n).filter fun b => (d+1)*p^b < n) ⊆ range a := by
      intro b hb
      apply mem_range.mpr
      by_contra! hab
      exact (not_lt_of_ge (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hab))))
        (mem_filter.mp hb).2
    exact h.not_ge ((card_le_card hsub).trans_eq (card_range _))
  · intro h
    have han : a < n := (Nat.lt_pow_self hp.one_lt).trans_le
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans h.le)
    have hsub : range (a+1) ⊆ ((range n).filter fun b => (d+1)*p^b < n) := by
      intro b hb
      have hba := Nat.le_of_lt_succ (mem_range.mp hb)
      exact mem_filter.mpr ⟨mem_range.mpr (hba.trans_lt han),
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hba)).trans_lt h⟩
    simpa using card_le_card hsub

private lemma uniqueP {p : ℕ} (hp : p.Prime) (x a : ℕ) (hx : ¬p ∣ x) :
    (x*p^a).factorization p = a := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  rw [Nat.factorization_mul hx0 (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hx, Nat.factorization_pow_self hp, zero_add]

private lemma countP {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    (∑ d ∈ range n with ¬p ∣ d+1, (depthP p d n - e)) = (n - 1) / p^e := by
  let S := ((range n).filter fun d => ¬p ∣ d+1).sigma
    (fun d => range (depthP p d n - e))
  have mem (d a : ℕ) : (⟨d,a⟩ : Σ _ : ℕ, ℕ) ∈ S ↔
      d < n ∧ ¬p ∣ d+1 ∧ (d+1)*p^a*p^e < n := by
    simp only [S, mem_sigma, mem_filter, mem_range, Nat.lt_sub_iff_add_lt,
      mem_depth hp, pow_add, mul_assoc, and_assoc]
  have hc : #S = #(Icc 1 ((n-1)/p^e)) := by
    apply card_bij (fun x _ => (x.1+1)*p^x.2)
    · rintro ⟨d,a⟩ hx
      have hl := ((mem d a).mp hx).2.2
      exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) (pow_pos hp.pos _),
        (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by dsimp; omega)⟩
    · rintro ⟨d,a⟩ hx ⟨f,b⟩ hy heq
      change (d+1)*p^a = (f+1)*p^b at heq
      have ha := uniqueP hp _ a ((mem d a).mp hx).2.1
      rw [heq, uniqueP hp _ b ((mem f b).mp hy).2.1] at ha
      subst b
      have := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a) heq
      congr 1; omega
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      have h3 := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mp h2
      have h4 : 0 < x*p^e := Nat.mul_pos h1 (pow_pos hp.pos _)
      obtain ⟨a,y,hy,hx'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : x ≠ 0) p hp.ne_one
      rw [mul_comm] at hx'
      have hyx : y ≤ x := hx' ▸ Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
      have hxn := Nat.le_mul_of_pos_right x (pow_pos hp.pos e)
      have hy0 : y ≠ 0 := by rintro rfl; exact hy (dvd_zero _)
      refine ⟨⟨y-1,a⟩, (mem _ _).mpr ?_, ?_⟩
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ y), ← hx']
        exact ⟨by omega, hy, by omega⟩
      · dsimp
        rw [Nat.sub_add_cancel (by omega : 1 ≤ y), ← hx']
  simpa [S, card_sigma, Nat.card_Icc] using hc

private lemma maxCount {p : ℕ} (hp : p.Prime) (a b e : ℕ) :
    (∑ d ∈ range (max a b) with ¬p ∣ d+1,
      max (depthP p d a) (depthP p d b - e)) = max (a-1) ((b-1)/p^e) := by
  let N := max (a-1) ((b-1)/p^e)
  let n := min (max a b) (N+1)
  have hn : n - 1 = N := by
    have := Nat.div_le_self (b-1) (p^e)
    unfold n N
    omega
  have heq (d : ℕ) : max (depthP p d a) (depthP p d b - e) = depthP p d n := by
    apply eq_of_forall_lt_iff
    intro i
    rw [lt_max_iff, Nat.lt_sub_iff_add_lt, mem_depth hp, mem_depth hp, mem_depth hp,
      pow_add, ← mul_assoc]
    have hx : 0 < (d+1)*p^i := Nat.mul_pos (Nat.succ_pos d) (pow_pos hp.pos i)
    have hy := Nat.mul_pos hx (pow_pos hp.pos e)
    have hz : (d+1)*p^i ≤ (b-1)/p^e ↔ (d+1)*p^i*p^e ≤ b-1 := Nat.le_div_iff_mul_le (pow_pos hp.pos e)
    unfold N at hn
    omega
  simp_rw [heq]
  have hc := countP hp n 0
  simp only [Nat.sub_zero, pow_zero, Nat.div_one, hn] at hc
  refine Eq.trans (Eq.symm (sum_subset (s₁ := (range n).filter fun d => ¬p ∣ d+1)
    (filter_subset_filter _ (range_mono (min_le_left _ _))) ?_)) hc
  intro d hd hd'
  have hdn : n ≤ d := le_of_not_gt fun h => hd' (mem_filter.mpr
    ⟨mem_range.mpr h, (mem_filter.mp hd).2⟩)
  apply Nat.eq_zero_of_not_pos
  rw [mem_depth hp, pow_zero, mul_one]
  omega

open Filter Topology

private theorem floor_limit (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℝ => N⁻¹ * (⌊N*x⌋₊ : ℝ)) atTop (𝓝 x) := by
  have h : Tendsto (fun N : ℝ => x - N⁻¹) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x) (f := atTop (α := ℝ))).sub
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have h' := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (N*x)).le
      (inv_nonneg.mpr hN.le)
    rw [inv_mul_cancel_left₀ hN.ne', mul_add, mul_one] at h'
    exact sub_le_iff_le_add.mpr h'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    have h' := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hN.le hx))
      (inv_nonneg.mpr hN.le)
    rwa [inv_mul_cancel_left₀ hN.ne'] at h'

private theorem div_limit (x : ℝ) (hx : 0 ≤ x) (D : ℕ) (hD : 0 < D) :
    Tendsto (fun N : ℝ => N⁻¹ * (((⌊N*x⌋₊-1)/D : ℕ) : ℝ)) atTop (𝓝 (x/D)) := by
  have hpos : (0:ℝ) < D := by exact_mod_cast hD
  have h := (floor_limit x hx).div_const (D:ℝ)
  have h' := h.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const 2)
  rw [zero_mul, sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    let a := ⌊N*x⌋₊
    have ha : a ≤ ((a-1)/D + 2)*D := by
      have ht := Nat.lt_mul_div_succ (a-1) hD
      rw [mul_add, mul_one] at ht
      rw [mul_comm, mul_add, mul_two]
      omega
    have hb : (a:ℝ)/D ≤ (((a-1)/D : ℕ):ℝ) + 2 :=
      (div_le_iff₀ hpos).mpr (by exact_mod_cast ha)
    have hu := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN.le)
    rw [← mul_div_assoc, mul_add] at hu
    exact sub_le_iff_le_add.mpr hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    let a := ⌊N*x⌋₊
    have ha : ((a-1)/D)*D ≤ a := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hb : (((a-1)/D : ℕ):ℝ) ≤ (a:ℝ)/D :=
      (le_div_iff₀ hpos).mpr (by exact_mod_cast ha)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN.le)

theorem profile (r t m p : ℕ) (h : (r,t,m) ∈ [(2,3,3),(4,2,12)]) (hp : p.Prime) :
    ∀ M : ℕ → ℕ → ℕ, (∀ k l, M k l =
      r / 2 * (max k l + max k (l - (if p = t then 1 else 0)))) →
    let depth := fun d n : ℕ =>
      ((List.range n).filter (fun i => decide (d * p^i < n))).length
    let W := fun a b : ℕ => ∑ d ∈ Finset.range (max a b),
      if p ∣ d+1 then 0 else M (depth (d+1) a) (depth (d+1) b)
    let s : ℝ := if p = t then p else 1
    ∀ H : ℝ → ℝ → ℝ,
    ContinuousOn (fun a : ℝ × ℝ => H a.1 a.2) {a | 0 ≤ a.1 ∧ 0 ≤ a.2} →
    (∀ x y a : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ a → H (a*x) (a*y) = a * H x y) →
    (∃ B : ℝ, ∀ a b : ℕ, |(W a b : ℝ) - H a b| ≤ B) →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      H x y = (r : ℝ)/2 * (max x y + max x (y/s))) := by
  intro M hM depth W s H hc hh ha x y hx hy
  obtain ⟨B, hB⟩ := ha
  let e : ℕ := if p = t then 1 else 0
  let D := p^e
  have hD : 0 < D := pow_pos hp.pos _
  have hs : (D:ℝ) = s := by
    by_cases ht : p = t <;> simp [D, e, s, ht]
  have hr : ((r/2:ℕ):ℝ) = (r:ℝ)/2 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hw (a b : ℕ) : W a b = r/2 *
      (max (a-1) (b-1) + max (a-1) ((b-1)/D)) := by
    have h0 := maxCount hp a b 0
    simp only [Nat.sub_zero, pow_zero, Nat.div_one] at h0
    unfold W
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    simp_rw [hM]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← h0, ← maxCount hp a b e]
    rfl
  let u (N z : ℝ) := N⁻¹ * (⌊N*z⌋₊ : ℝ)
  have hxy : Tendsto (fun N => (u N x, u N y)) atTop
      (𝓝[{a : ℝ × ℝ | 0 ≤ a.1 ∧ 0 ≤ a.2}] (x,y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(floor_limit x hx).prodMk_nhds (floor_limit y hy), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact ⟨mul_nonneg (inv_nonneg.mpr hN.le) (Nat.cast_nonneg _),
      mul_nonneg (inv_nonneg.mpr hN.le) (Nat.cast_nonneg _)⟩
  have hH : Tendsto (fun N => H (u N x) (u N y)) atTop (𝓝 (H x y)) :=
    (hc (x,y) ⟨hx,hy⟩).tendsto.comp hxy
  have hErr := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const B
  rw [zero_mul] at hErr
  have hW : Tendsto (fun N : ℝ => N⁻¹ * (W ⌊N*x⌋₊ ⌊N*y⌋₊ : ℝ)) atTop (𝓝 (H x y)) := by
    have lo := hH.sub hErr
    have hi := hH.add hErr
    rw [sub_zero] at lo
    rw [add_zero] at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      unfold u
      rw [hh _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (inv_nonneg.mpr hN.le),
        ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
      linarith only [(abs_le.mp (hB ⌊N*x⌋₊ ⌊N*y⌋₊)).1]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      unfold u
      rw [hh _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (inv_nonneg.mpr hN.le),
        ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
      linarith only [(abs_le.mp (hB ⌊N*x⌋₊ ⌊N*y⌋₊)).2]
  have hx' := div_limit x hx 1 (by decide)
  have hy' := div_limit y hy 1 (by decide)
  have hz := div_limit y hy D hD
  simp only [Nat.div_one, Nat.cast_one, div_one] at hx' hy'
  rw [hs] at hz
  refine tendsto_nhds_unique hW
    ((((hx'.max hy').add (hx'.max hz)).const_mul ((r:ℝ)/2)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [hw, Nat.cast_mul, hr, Nat.cast_add, Nat.cast_max, Nat.cast_max,
    mul_left_comm N⁻¹, mul_add N⁻¹, mul_max_of_nonneg _ _ (inv_nonneg.mpr hN.le),
    mul_max_of_nonneg _ _ (inv_nonneg.mpr hN.le)]

end RootPair
end
