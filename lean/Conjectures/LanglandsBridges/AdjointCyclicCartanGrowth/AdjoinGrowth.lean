import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Adjoin

noncomputable section
open scoped Classical
namespace ACG

private theorem exp_enlarge {t R : ℝ} {f : ℕ → ℕ}
    (ht : 0 < t) (hr : t ≤ R) (hb : ExpBound t f) : ExpBound R f := by
  obtain ⟨C, hC, h⟩ := hb
  exact ⟨C, hC, fun n => (h n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hr n) hC.le)⟩

private theorem gap_pow {t R : ℝ} (ht : 0 < t) (hr : t < R) (n : ℕ) :
    ((n : ℝ) + 1) * t ^ n * (R - t) ≤ R ^ (n + 1) - t ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((n : ℝ) + 1) * t ^ n * (R - t) * t + t ^ (n + 1) * (R - t) := by
        push_cast
        ring
      _ ≤ (R ^ (n + 1) - t ^ (n + 1)) * t + R ^ (n + 1) * (R - t) := by
        exact add_le_add (mul_le_mul_of_nonneg_right ih ht.le)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hr.le _) (sub_nonneg.mpr hr.le))
      _ = _ := by ring

private theorem exp_adjoin_step {t R : ℝ} {f g : ℕ → ℕ}
    (ht : 0 < t) (hr : t < R) (hb : ExpBound t f)
    (hg : ∀ n, g (n+1) ≤ f (n+1) + (n+1) * f n) : ExpBound R g := by
  obtain ⟨C, hC, h⟩ := hb
  have hgap := sub_pos.mpr hr
  have hR := ht.trans hr
  refine ⟨C + C / (R - t) + (g 0 : ℝ), by positivity, ?_⟩
  intro n
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    exact le_add_of_nonneg_left (by positivity)
  | succ n =>
    have hlin : ((n : ℝ) + 1) * t ^ n ≤ R ^ (n+1) / (R-t) :=
      (le_div_iff₀ hgap).mpr ((gap_pow ht hr n).trans
        (sub_le_self _ (pow_nonneg ht.le _)))
    calc
      _ ≤ (f (n+1) : ℝ) + ((n : ℝ) + 1) * (f n : ℝ) := by exact_mod_cast hg n
      _ ≤ C * R ^ (n+1) + ((n : ℝ) + 1) * (C * t ^ n) := by
        exact add_le_add ((h _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ht.le hr.le _) hC.le)) (mul_le_mul_of_nonneg_left (h n) (by positivity))
      _ = C * R ^ (n+1) + C * (((n : ℝ) + 1) * t ^ n) := by ring
      _ ≤ C * R ^ (n+1) + C * (R ^ (n+1) / (R-t)) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlin hC.le)
      _ = (C + C / (R-t)) * R ^ (n+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (pow_nonneg hR.le _)

theorem adjoin_growth {A : Type} [Fintype A] [DecidableEq A]
    {N : A → A → Prop} {S : Finset A} (hp : Poset N) (hu : universal N S)
    {J L : Finset A} (hsub : J ⊆ L) (hsp : ∀ x ∈ L, x ∉ J → x ∉ S)
    {t R : ℝ} (ht : 0 < t) (hr : t < R) (hb : ExpBound t (numN N J)) :
    ExpBound R (numN N L) := by
  suffices h : ∀ u : ℝ, t < u → ExpBound u (numN N ((L \ J) ∪ J)) by
    rw [Finset.sdiff_union_of_subset hsub] at h
    exact h R hr
  refine Finset.induction_on' (L \ J)
    (motive := fun D => ∀ u : ℝ, t < u → ExpBound u (numN N (D ∪ J))) ?_ ?_
  · intro u htu
    rw [Finset.empty_union]
    exact exp_enlarge ht htu.le hb
  · intro x D hx _ hxD ih u htu
    obtain ⟨hxL, hxJ⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨v, htv, hvu⟩ := exists_between htu
    rw [Finset.insert_union]
    exact exp_adjoin_step (ht.trans htv) hvu (ih v htv)
      (numN_add hp hu (D ∪ J) (hsp x hxL hxJ) (by simp [hxD, hxJ]))

private theorem tiny_pair {R : ℝ} {f g : ℕ → ℕ} (hf : Tiny R f) (hg : Tiny R g) :
    Tiny R (fun n => f n + g n) := by
  obtain ⟨t, ht, htR, hf⟩ := hf
  obtain ⟨u, hu, huR, hg⟩ := hg
  obtain ⟨C, hC, h⟩ := exp_enlarge ht (le_max_left t u) hf
  obtain ⟨D, hD, k⟩ := exp_enlarge hu (le_max_right t u) hg
  refine ⟨max t u, lt_max_of_lt_left ht, max_lt htR huR, C + D, add_pos hC hD, ?_⟩
  intro n
  rw [Nat.cast_add, add_mul]
  exact add_le_add (h n) (k n)

theorem tiny_sum_finset {ι : Type} {R : ℝ} (hr : 0 < R) (s : Finset ι)
    (f : ι → ℕ → ℕ) (hf : ∀ i ∈ s, Tiny R (f i)) {g : ℕ → ℕ}
    (hg : ∀ n, g n ≤ ∑ i ∈ s, f i n) : Tiny R g := by
  suffices h : Tiny R (fun n => ∑ i ∈ s, f i n) by
    obtain ⟨t, ht, htr, C, hC, h⟩ := h
    exact ⟨t, ht, htr, C, hC, fun n => (Nat.cast_le.mpr (hg n)).trans (h n)⟩
  clear hg
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t, ht, htr⟩ := exists_between hr
    refine ⟨t, ht, htr, 1, one_pos, fun n => ?_⟩
    simp only [Finset.sum_empty, Nat.cast_zero, one_mul]
    exact pow_nonneg ht.le n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact tiny_pair (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem tiny_sum {ι : Type} [Fintype ι] {R : ℝ} (hr : 0 < R)
    (f : ι → ℕ → ℕ) (hf : ∀ i, Tiny R (f i)) {g : ℕ → ℕ}
    (hg : ∀ n, g n ≤ ∑ i, f i n) : Tiny R g :=
  tiny_sum_finset hr Finset.univ f (fun i _ => hf i) hg

end ACG
