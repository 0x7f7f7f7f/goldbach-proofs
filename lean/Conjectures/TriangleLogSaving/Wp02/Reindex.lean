import Conjectures.TriangleLogSaving.Wp02.Step

noncomputable section
namespace WLo
open Real Finset
open scoped Classical

private theorem ri_strip (s : Finset ℕ) (b c a : ℝ) (ha : 1 ≤ a) (hw : c - b ≤ 5*a)
    (hs : ∀ j ∈ s, b ≤ (j : ℝ) * log 2 ∧ (j : ℝ) * log 2 ≤ c) :
    (s.card : ℝ) ≤ 11*a := by
  by_cases h : s.Nonempty
  · let i := s.min' h
    let k := s.max' h
    have hi := (hs i (s.min'_mem h)).1
    have hk := (hs k (s.max'_mem h)).2
    have hik : i ≤ k := s.min'_le k (s.max'_mem h)
    have hcard : s.card ≤ k + 1 - i := by
      rw [← Nat.card_Icc]
      exact card_le_card (fun j hj => mem_Icc.mpr ⟨s.min'_le j hj,s.le_max' j hj⟩)
    have hreal : (s.card : ℝ) ≤ (k:ℝ) + 1 - i := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show s.card + i ≤ k + 1 by omega)
    have hh : (i:ℝ) ≤ k := by exact_mod_cast hik
    have hh' := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
      (sub_nonneg.mpr hh)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    linarith

private theorem ri_cut {x : ℝ} {i : ℕ} (h : cut x i) : i ∈ J x := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), h⟩
  change (i:ℝ) ≤ log x / log 2
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr h.2.le

private theorem ri_cover {X x a : ℝ} {j k : ℕ} (_hL : 1 ≤ log X) (ha : 1 ≤ a)
    (hx : 1 ≤ x) (h : |log x - log X| ≤ a) (hd : |(k:ℝ) - j| ≤ a)
    (hl : ¬ ((j:ℝ)*log 2 ≤ (log X)^(2/3:ℝ) + 2*a))
    (hr : ¬ (log X - 5*a ≤ (j:ℝ)*log 2)) :
    16 ≤ x ∧ k ∈ J x := by
  have h0 : 0 ≤ (j:ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h16 : log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hs : |(k:ℝ)*log 2 - (j:ℝ)*log 2| ≤ a := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    exact (mul_le_mul hd (show log 2 ≤ 1 by linarith [log_two_lt_d9])
      (log_nonneg (by norm_num)) ha0).trans_eq (mul_one _)
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have hv : (log x)^(2/3:ℝ) ≤ (log X)^(2/3:ℝ) + a := by
    calc
      _ ≤ (log X + a)^(2/3:ℝ) :=
        rpow_le_rpow (log_nonneg hx) (by linarith) (by norm_num)
      _ ≤ (log X)^(2/3:ℝ) + a^(2/3:ℝ) :=
        rpow_add_le_add_rpow (by linarith) ha0 (by norm_num) (by norm_num)
      _ ≤ _ := add_le_add_right (by
        simpa using rpow_le_rpow_of_exponent_le ha (show (2/3:ℝ) ≤ 1 by norm_num)) _
  refine ⟨?_, ri_cut ⟨by linarith, by linarith⟩⟩
  exact (log_le_log_iff (by norm_num : (0:ℝ) < 16) (by linarith : 0 < x)).mp (by linarith)

private theorem ri_D {L l t a : ℝ} (hL : 1 ≤ L) (hl : 0 ≤ l) (ha : 1 ≤ a)
    (ht : 0 < t) (h : l ≤ L + a) :
    D l t ≤ 8*a^4*D L t := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have hu : l ≤ 2*a*L := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hL)]
  have hv : l^3 ≤ 8*a^4*L^3 := by
    calc
      _ ≤ (2*a*L)^3 := by gcongr
      _ = 8*a^3*L^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hw : l ≤ 8*a^4*L := by
    apply hu.trans
    have hh : a ≤ a^4 := le_self_pow₀ ha (by decide)
    gcongr; linarith
  unfold D
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
  exact add_le_add (div_le_div_of_nonneg_right hv (by positivity))
    (div_le_div_of_nonneg_right hw (by positivity))

theorem ri_pay {L t a K : ℝ} (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hK : 1 ≤ K) (ht : 0 < t) (hb : t ≤ K * (L+a)^2) :
    22*a ≤ 44*K*a^4 * D L t := by
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := by linarith
  have hu : L+a ≤ 2*a*L := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hL)]
  have hv : √t ≤ K * (L+a) := by
    apply sqrt_le_iff.mpr
    rw [mul_pow]
    exact ⟨by positivity, hb.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))⟩
  calc
    _ ≤ 44*K*a^4 * L / √t := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ 22*a * (K*(2*a*L)) := by gcongr; exact hv.trans (by gcongr)
        _ = 44*K*a^2 * L := by ring
        _ ≤ _ := by gcongr; norm_num
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
theorem reindex :
    ∃ C : ℝ, 0 < C ∧ ∀ (X x a K : ℝ) (s : Finset ℕ) (f : ℕ → ℝ) (φ : ℕ → ℕ),
      16 ≤ X → 1 ≤ x → 1 ≤ a → 1 ≤ K →
      |Real.log x - Real.log X| ≤ a → (∀ j ∈ s, |(φ j : ℝ) - j| ≤ a) →
      Set.InjOn φ (↑s) → s ⊆ J X →
      (∀ j ∈ s, f (φ j) ≤ K * (Real.log X + a)^2) →
      (16 ≤ x → Wk (Real.log x) (J x) f K) →
      Wk (Real.log X) s (fun j => f (φ j)) (C * K * a^4) := by
  refine ⟨52, by norm_num, ?_⟩
  intro X x a K s f φ hX hx ha hK hdiff hshift hinj hsub hbound hw t ht
  have hL : 1 ≤ log X := by
    have h := log_le_log (by norm_num : (0:ℝ) < 16) hX
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have hL0 : 0 < log X := by linarith
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := by linarith
  have hD : 0 ≤ D (log X) t := by unfold D; positivity
  let v := s.filter fun j => t < f (φ j)
  change (v.card : ℝ) ≤ _
  by_cases hv : v.Nonempty
  · let b := (log X)^(2/3:ℝ)
    let lo := v.filter fun j : ℕ => (j:ℝ)*log 2 ≤ b + 2*a
    let hi := v.filter fun j : ℕ => log X - 5*a ≤ (j:ℝ)*log 2
    let good := v.filter fun j : ℕ => 16 ≤ x ∧ φ j ∈ J x
    have hvs : v ⊆ s := filter_subset _ _
    have hc : ∀ j ∈ v, cut X j := fun j hj => (mem_filter.mp (hsub (hvs hj))).2
    have hlo : (lo.card:ℝ) ≤ 11*a := by
      apply ri_strip lo b (b+2*a) a ha (by linarith)
      intro j hj
      obtain ⟨hvj,hj'⟩ := mem_filter.mp hj
      exact ⟨(hc j hvj).1,hj'⟩
    have hhi : (hi.card:ℝ) ≤ 11*a := by
      apply ri_strip hi (log X-5*a) (log X) a ha (by linarith)
      intro j hj
      obtain ⟨hvj,hj'⟩ := mem_filter.mp hj
      exact ⟨hj',(hc j hvj).2.le⟩
    have hcov : v ⊆ lo ∪ hi ∪ good := by
      intro j hj
      simp only [lo, hi, good, mem_union, mem_filter, hj, true_and]
      by_cases hl : (j:ℝ)*log 2 ≤ b + 2*a
      · exact Or.inl (Or.inl hl)
      by_cases hr : log X - 5*a ≤ (j:ℝ)*log 2
      · exact Or.inl (Or.inr hr)
      exact Or.inr (ri_cover hL ha hx hdiff (hshift j (hvs hj)) hl hr)
    have hg : (good.card : ℝ) ≤ K * (8*a^4 * D (log X) t) := by
      by_cases hx' : 16 ≤ x
      · have him : good.card ≤ ((J x).filter fun i => t < f i).card := by
          apply card_le_card_of_injOn φ
          · intro j hj
            obtain ⟨hvj,_,hj'⟩ := mem_filter.mp hj
            exact mem_filter.mpr ⟨hj',(mem_filter.mp hvj).2⟩
          · exact hinj.mono fun _ hj => hvs (mem_filter.mp hj).1
        exact (Nat.cast_le.mpr him).trans ((hw hx' t ht).trans (mul_le_mul_of_nonneg_left
          (ri_D hL (log_nonneg hx) ha ht (by linarith [(abs_le.mp hdiff).2])) hK0.le))
      · simp only [good, hx', false_and, filter_false, card_empty, Nat.cast_zero]
        positivity
    have hcard : v.card ≤ lo.card + hi.card + good.card :=
      (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    obtain ⟨j,hj⟩ := hv
    have hb := ri_pay hL ha hK ht ((mem_filter.mp hj).2.le.trans (hbound j (hvs hj)))
    have hc' : (v.card:ℝ) ≤ (lo.card:ℝ) + hi.card + good.card := by exact_mod_cast hcard
    linarith only [hc',hlo,hhi,hg,hb]
  · rw [not_nonempty_iff_eq_empty.mp hv, card_empty, Nat.cast_zero]
    positivity

end WLo
