import Conjectures.TriangleLogSaving.Zj04.Base

noncomputable section
namespace ZReg

private theorem sample_slope (f : ℕ → ℝ → ℝ)
    (hf : ∀ k t, HasDerivAt (f k) (f (k+1) t) t) (k : ℕ) {u v : ℝ} (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, f (k+1) t = (f k v - f k u) / (v - u) :=
  exists_hasDerivAt_eq_slope _ _ huv
    (fun t _ => (hf k t).continuousAt.continuousWithinAt) (fun t _ => hf k t)

private theorem sample_block (f : ℕ → ℝ → ℝ)
    (hf : ∀ k t, HasDerivAt (f k) (f (k+1) t) t)
    {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (w : Fin 8 → ℝ) (hs : ∀ i j, i < j → d ≤ w j - w i)
    (hv : ∀ i, |f 0 (w i)| ≤ B) (k : ℕ) (i j : Fin 8)
    (hij : i.val + 2^k ≤ j.val + 1) :
    ∃ t ∈ Set.Icc (w i) (w j), |f k t| ≤ (2/d)^k * B := by
  induction k generalizing i j with
  | zero =>
    have hw : w i ≤ w j := by
      rcases (show i ≤ j by simp only [pow_zero] at hij; omega).eq_or_lt with h | h
      · exact le_of_eq (congrArg w h)
      · exact sub_nonneg.mp (hd.le.trans (hs i j h))
    exact ⟨w i, ⟨le_rfl, hw⟩, by simpa using hv i⟩
  | succ k ih =>
    rw [pow_succ] at hij
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    let p : Fin 8 := ⟨i.val + 2^k - 1, by omega⟩
    let q : Fin 8 := ⟨i.val + 2^k, by omega⟩
    obtain ⟨u, hu, hfu⟩ := ih i p (by dsimp [p]; omega)
    obtain ⟨v, hv', hfv⟩ := ih q j (by dsimp [q]; omega)
    have hsep : d ≤ v - u :=
      (hs p q (by rw [Fin.lt_def]; dsimp [p, q]; omega)).trans
        (sub_le_sub hv'.1 hu.2)
    have hpos := hd.trans_le hsep
    obtain ⟨t, ht, he⟩ := sample_slope f hf k (sub_pos.mp hpos)
    refine ⟨t, ⟨hu.1.trans ht.1.le, ht.2.le.trans hv'.2⟩, ?_⟩
    rw [he, abs_div, abs_of_pos hpos]
    calc
      _ ≤ ((2/d)^k * B + (2/d)^k * B) / d :=
        (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hfv hfu)) hpos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hd hsep)
      _ = (2/d)^(k+1) * B := by rw [pow_succ]; ring

theorem sample (d r : ℝ) (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 < r)
    (a b : Fin 4 → ℂ) (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hm : ∀ u ∈ box, ∀ k : ℕ, k ≤ 4 → ‖J a b k u‖ ≤ M)
    (w : Fin 8 → ℝ) (hw : ∀ i, w i ∈ box)
    (hs : ∀ i j, i < j → d ≤ w j - w i) (hl : w 7 - w 0 ≤ r)
    (hv : ∀ i, ‖J a b 0 (w i)‖ ≤ B) :
    ∀ k : ℕ, k ≤ 3 → ‖J a b k (w 0)‖ ≤ 2 * (2/d)^3 * B + 2 * M * r := by
  intro k hk
  have part (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      |L (J a b k (w 0))| ≤ (2/d)^3 * B + M * r := by
    let f : ℕ → ℝ → ℝ := fun n => L ∘ J a b n
    have hf : ∀ n t, HasDerivAt (f n) (f (n+1) t) t :=
      fun n t => L.hasFDerivAt.comp_hasDerivAt t (derivJ a b n t)
    have hsize : (0 : Fin 8).val + 2^k ≤ (7 : Fin 8).val + 1 := by
      simpa using (show 2^k ≤ (2:ℕ)^3 from pow_le_pow_right₀ (by decide) hk)
    obtain ⟨t, ht, hft⟩ := sample_block f hf hd hB w hs
      (fun i => (hL _).trans (hv i)) k 0 7 hsize
    have hd2 : 1 ≤ 2/d := (one_le_div hd).mpr (by linarith)
    have hbound := hft.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd2 hk) hB)
    have hdiff : |f k (w 0) - f k t| ≤ M * r := by
      rcases ht.1.eq_or_lt with h | h
      · rw [h, sub_self, abs_zero]
        exact mul_nonneg hM hr.le
      obtain ⟨u, hu, he⟩ := sample_slope f hf k h
      have hu' : u ∈ box := Set.ordConnected_Icc.out (hw 0) (hw 7)
        ⟨hu.1.le, hu.2.le.trans ht.2⟩
      have hnum : |f (k+1) u| ≤ M := (hL _).trans (hm u hu' (k+1) (by omega))
      have hpos := sub_pos.mpr h
      rw [he, abs_div, abs_of_pos hpos] at hnum
      rw [abs_sub_comm]
      exact ((div_le_iff₀ hpos).mp hnum).trans
        (mul_le_mul_of_nonneg_left ((sub_le_sub ht.2 (le_refl (w 0))).trans hl) hM)
    calc
      _ = |f k t + (f k (w 0) - f k t)| := by rw [add_sub_cancel]; rfl
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hbound hdiff)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (part Complex.reCLM Complex.abs_re_le_norm)
    (part Complex.imCLM Complex.abs_im_le_norm)).trans (le_of_eq (by ring))

end ZReg
