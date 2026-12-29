import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Defs
import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Beta

noncomputable section
namespace Pic
open Filter Topology

private def row (p q i m : ℕ) : ℝ :=
  (∑ n ∈ (Finset.range (m+1)).filter (fun n => n % 3 = i),
    (n:ℝ)^p * ((m-n:ℕ):ℝ)^q) / (m:ℝ)^(p+q+1)

private lemma decomp (p g m r : ℕ) (hr : m % 3 = r) :
    multW (main mask p) (main (fun n => coef g n * fact p g) (deg p g)) m /
        (m:ℝ)^(p+deg p g+1) =
    (coef g (r+2) * row p (deg p g) 1 m +
      coef g (r+1) * row p (deg p g) 2 m) * fact p g := by
  unfold multW row
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_mul_eq_mul_div]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnm := Finset.mem_range.mp hn
  rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with h|h|h
  · simp [main, mask, h]
  · have he : coef g (m-n) = coef g (r+2) := by
      unfold coef
      simp only [show (3 ∣ m-n) = (3 ∣ r+2) by apply propext; omega]
    simp [main, mask, he, h]
    ring
  · have he : coef g (m-n) = coef g (r+1) := by
      unfold coef
      simp only [show (3 ∣ m-n) = (3 ∣ r+1) by apply propext; omega]
    simp [main, mask, he, h]
    ring

private lemma rec_coef (g r : ℕ) (hr : r < 3) :
    (coef g (r+2) + coef g (r+1)) / 3 = coef (g+1) r := by
  unfold coef
  interval_cases r <;> norm_num [pow_succ] <;> ring

private lemma rec_fact (p g : ℕ) (hg : 1 ≤ g) :
    (((p.factorial:ℝ) * (deg p g).factorial / (p+deg p g+1).factorial) * fact p g) =
      fact p (g+1) := by
  have he : deg p (g+1) = p + deg p g + 1 := by
    unfold deg
    rw [Nat.mul_succ]
    have : 0 < (p+1)*g := Nat.mul_pos (by omega) hg
    omega
  unfold fact
  rw [he, pow_succ]
  have hn : ((deg p g).factorial:ℝ) ≠ 0 := by positivity
  field_simp

private lemma model_aux (p g : ℕ) (hg : 1 ≤ g)
    (hb : ∀ i, i < 3 → Tendsto (row p (deg p g) i) atTop
      (𝓝 ((p.factorial:ℝ) * (deg p g).factorial / (p+deg p g+1).factorial / 3))) :
    tends (multW (main mask p) (main (fun n => coef g n * fact p g) (deg p g)))
      (fun n => coef (g+1) n * fact p (g+1)) (p+deg p g+1) := by
  let f := fun r m : ℕ =>
    (coef g (r+2) * row p (deg p g) 1 m +
      coef g (r+1) * row p (deg p g) 2 m) * fact p g - coef (g+1) r * fact p (g+1)
  have ht (r : ℕ) (hr : r < 3) : Tendsto (f r) atTop (𝓝 0) := by
    have h := ((((hb 1 (by decide)).const_mul (coef g (r+2))).add
      ((hb 2 (by decide)).const_mul (coef g (r+1)))).mul_const (fact p g)).sub_const
        (coef (g+1) r * fact p (g+1))
    convert h using 2
    rw [← rec_coef g r hr, ← rec_fact p g hg]
    ring
  unfold tends
  intro s hs
  change ∀ᶠ m : ℕ in atTop, _ ∈ s
  filter_upwards [(ht 0 (by decide)).eventually hs, (ht 1 (by decide)).eventually hs,
    (ht 2 (by decide)).eventually hs] with m h0 h1 h2
  have he : coef (g+1) m = coef (g+1) (m % 3) := by
    unfold coef
    simp only [show (3 ∣ m) = (3 ∣ m % 3) by apply propext; omega]
  rw [decomp p g m (m % 3) rfl, he]
  change f (m % 3) m ∈ s
  rcases show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega with h|h|h
  · rw [h]; exact h0
  · rw [h]; exact h1
  · rw [h]; exact h2

theorem model (p g : ℕ) (hg : 1 ≤ g) :
    tends (multW (main mask p) (main (fun n => coef g n * fact p g) (deg p g)))
      (fun n => coef (g+1) n * fact p (g+1)) (p+deg p g+1) := by
  exact model_aux p g hg (beta p (deg p g))

end Pic
