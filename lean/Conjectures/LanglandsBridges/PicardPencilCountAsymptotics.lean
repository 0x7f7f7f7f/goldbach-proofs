import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Series
import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Model
import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Weight
import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Ratio

theorem Conjectures.LanglandsBridges.PicardPencilCountAsymptotics : (by
  classical
  exact
    ∀ (g b : ℕ) (R : ℝ) (L : ℕ → ℕ),
      1 < g → 0 < b → 0 < R →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * (L n : ℝ) / R ^ n)
        Filter.atTop (nhds (1 : ℝ)) →
      let lists := fun (m : ℕ) =>
        (((Finset.range (m + 1)).filter (fun n => n % 3 ≠ 0)).powersetCard g).filter
          (fun S => (∑ n ∈ S, n) = m)
      let c := fun (m : ℕ) =>
        ((2 : ℝ) ^ g + (-1 : ℝ) ^ g *
          ((if 3 ∣ m then (3 : ℝ) else 0) - 1)) / 3 ^ g
      let points := fun (m : ℕ) =>
        (Nat.factorial g : ℝ) * ∑ S ∈ lists m, ∏ n ∈ S, (n : ℝ) ^ 2
      let mass := fun (m : ℕ) =>
        (b : ℝ) * (Nat.factorial g : ℝ) *
          ∑ S ∈ lists m, ∏ n ∈ S, (n : ℝ) ^ 2 * (L n : ℝ)
      Filter.Tendsto (fun m : ℕ =>
        points m / (c m * 2 ^ g * (m : ℝ) ^ (3 * g - 1) /
          (Nat.factorial (3 * g - 1) : ℝ))) Filter.atTop (nhds (1 : ℝ)) ∧
      Filter.Tendsto (fun m : ℕ =>
        mass m / ((b : ℝ) * c m * R ^ m * (m : ℝ) ^ (2 * g - 1) /
          (Nat.factorial (2 * g - 1) : ℝ))) Filter.atTop (nhds (1 : ℝ))) := by
  intro g b R L hg hb hR hL lists c points mass
  have hh : 1 ≤ g := by omega
  constructor
  · let f := fun n : ℕ => (n:ℝ)^2
    have hf : Pic.tends (Pic.first f) Pic.mask 2 := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n:ℝ) := by positivity
      dsimp [Pic.first, Pic.mask, f]
      split <;> simp [ne_of_gt hn']
    have hs := Pic.series_aux f 2 (fun n => sq_nonneg _) hf
      ⟨1,by norm_num,by intro n; simp [f]⟩ (Pic.model 2) g hh
    have hr := Pic.ratio 2 g hg hs
    rw [show ((2:ℕ).factorial:ℝ) = 2 by norm_num [Nat.factorial]] at hr
    exact hr
  · obtain ⟨hf,hm,he⟩ := Pic.weight L R hR hL
    let f := fun n : ℕ => (n:ℝ)^2 * (L n : ℝ) / R^n
    have hs := Pic.series_aux f 1 (by intro n; unfold f; positivity) hf hm (Pic.model 1) g hh
    have hr := Pic.ratio 1 g hg hs
    refine hr.congr' (Filter.Eventually.of_forall fun m => ?_)
    dsimp only
    unfold f
    rw [he g m]
    simp only [Nat.factorial_one,Nat.cast_one,one_pow,mul_one]
    change (Pic.sumW (fun n : ℕ => (n:ℝ)^2 * (L n:ℝ)) g m / R^m) /
      (c m * (m:ℝ)^(2*g-1) / ((2*g-1).factorial:ℝ)) = _
    dsimp only [mass, Pic.sumW, Pic.parts, lists]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    have hh' : (b:ℝ) ≠ 0 := by positivity
    field_simp
