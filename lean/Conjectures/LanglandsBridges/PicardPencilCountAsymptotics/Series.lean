import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Error
import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Peel
import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Perturb
noncomputable section
namespace Pic
open Filter Topology
open scoped Classical

private theorem single (w : ℕ → ℝ) (m : ℕ) : sumW w 1 m = first w m := by
  have hs : parts 1 m = if m % 3 ≠ 0 then {({m} : Finset ℕ)} else ∅ := by
    ext S
    rw [parts, Finset.mem_filter, Finset.mem_powersetCard]
    by_cases h : m % 3 ≠ 0
    · rw [ite_eq_left h, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_,hc⟩,ht⟩
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
        simp only [Finset.sum_singleton] at ht
        rw [ht]
      · rintro rfl
        simp [h]
    · simp only [ite_eq_right h, Finset.notMem_empty, iff_false]
      rintro ⟨⟨ht,hc⟩,he⟩
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.sum_singleton] at he
      subst i
      exact h (Finset.mem_filter.mp (ht (Finset.mem_singleton_self m))).2
  unfold sumW first
  rw [hs]
  split <;> simp

private theorem init (w : ℕ → ℝ) (p : ℕ) (hf : tends (first w) mask p) :
    tends (sumW w 1) (fun n => coef 1 n * fact p 1) (deg p 1) := by
  have he : deg p 1 = p := by simp [deg]
  have hp : fact p 1 = 1 := by
    rw [fact, he, pow_one, div_self]
    positivity
  have hb : coef 1 = mask := by
    ext m
    unfold coef mask
    by_cases h : m % 3 = 0 <;> norm_num [Nat.dvd_iff_mod_eq_zero,h]
  simpa only [he, hp, single, hb, mul_one, tends] using hf

private theorem bounded (p g : ℕ) :
    ∃ C : ℝ, ∀ n, |coef g n * fact p g| ≤ C := by
  refine ⟨max |coef g 0 * fact p g| |coef g 1 * fact p g|,?_⟩
  intro n
  by_cases h : 3 ∣ n
  · apply le_max_of_le_left
    simp [coef,h]
  · apply le_max_of_le_right
    simp [coef,h]

theorem series_aux (w : ℕ → ℝ) (p : ℕ) (hw : ∀ n, 0 ≤ w n)
    (hf : tends (first w) mask p)
    (hh : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, w n ≤ C * (n:ℝ)^p)
    (step : ∀ g : ℕ, 1 ≤ g →
      tends (multW (main mask p) (main (fun n => coef g n * fact p g) (deg p g)))
        (fun n => coef (g+1) n * fact p (g+1)) (p+deg p g+1))
    (g : ℕ) (hg : 1 ≤ g) :
    tends (sumW w g) (fun n => coef g n * fact p g) (deg p g) := by
  induction g, hg using Nat.le_induction with
  | base => exact init w p hf
  | succ g hg ih =>
    have hp := perturb hf ih (by
      refine ⟨1, fun n => ?_⟩
      unfold mask
      split <;> simp) (bounded p g)
    have he : Tendsto (fun m : ℕ =>
        (multW (first w) (sumW w g) m - sumW w (g+1) m) / (m:ℝ)^(p+deg p g+1)) atTop (𝓝 0) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
      exact error hw k p hh (fun m => peel hw (k+1) m (by omega))
    have hd : deg p (g+1) = p + deg p g + 1 := by
      unfold deg
      have : 1 ≤ (p+1)*g := Nat.mul_pos (Nat.succ_pos _) hg
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hd]
    have hf := (step g hg).add hp |>.sub he
    simp only [add_zero, sub_zero] at hf
    refine hf.congr' (Eventually.of_forall fun m => ?_)
    dsimp
    ring

end Pic
