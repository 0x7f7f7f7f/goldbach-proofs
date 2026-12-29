import Conjectures.TriangleLogSaving.Dg03.VdC.Box

/-!
Use shifts three times as far apart as the current radius. Since each
direction has a nonzero first coordinate, every off-diagonal term now
contains twice as many distinct translates.
-/
namespace Dg03.VdC
noncomputable section
open Finset

variable {N m : ℕ} {S : Finset Point} {d : Point}

def Direction (N : ℕ) (d : Point) : Prop :=
  d.1 ≠ 0 ∧ |d.1| ≤ (L N : ℤ)^3 ∧ |d.2.1| ≤ (L N : ℤ)^3 ∧ |d.2.2| ≤ (L N : ℤ)^3

def move (d : Point) (k : ℤ) : Point := (k * d.1, k * d.2.1, k * d.2.2)

def step (N m : ℕ) (d : Point) (i : ℕ) : Point :=
  move d (i * (3 * (scale N : ℤ)^m))

private def width (N m : ℕ) : ℤ :=
  (scale N : ℤ)^m * (trials N : ℤ) * (L N : ℤ)^3

private lemma coord {a : ℤ} (ha : |a| ≤ (L N : ℤ)^3) {i : ℕ} (hi : i < trials N) :
    |(i : ℤ) * (3 * (scale N : ℤ)^m) * a| ≤ 3 * width N m := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i : ℤ) * (3 * (scale N : ℤ)^m))]
  calc
    _ ≤ (trials N : ℤ) * (3 * (scale N : ℤ)^m) * (L N : ℤ)^3 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (by positivity))
        ha (abs_nonneg _) (by positivity)
    _ = _ := by unfold width; ring

private lemma budget (h : Large N) (hm : 1 ≤ m) :
    (scale N : ℤ)^m + 2 * (3 * width N m) ≤ (scale N : ℤ)^(2*m) := by
  have ht : 1 ≤ (trials N : ℤ) := by exact_mod_cast h.tp
  have hl : 64 ≤ (L N : ℤ) := by exact_mod_cast h.hL
  have hs : 1 ≤ (scale N : ℤ) := by
    have := h.scale_four
    omega
  have hw : (scale N : ℤ)^m ≤ width N m :=
    (le_mul_of_one_le_right (by positivity) ht).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by omega)))
  have hn : 0 ≤ width N m := by unfold width; positivity
  calc
    _ ≤ 7 * width N m := by omega
    _ ≤ (L N : ℤ) * width N m := mul_le_mul_of_nonneg_right (by omega) hn
    _ = (scale N : ℤ)^(m+1) := by
      rw [pow_succ (scale N : ℤ) m, width, scale, trials]
      push_cast
      rw [pow_add]
      ring
    _ ≤ _ := pow_le_pow_right₀ hs (by omega)

lemma step_inside (h : Large N) (hm : 1 ≤ m) (hr : 2*m ≤ R N ^ 3)
    (hd : Direction N d) (hs : Box N S) :
    ∀ i < trials N, ∀ z ∈ S, z - step N m d i ∈ outer N := by
  have hb := budget h hm
  have hw : 4 * (scale N : ℤ)^(2*m) ≤ (N : ℤ) := by exact_mod_cast h.rad hr
  have hp : 0 ≤ (scale N : ℤ)^m := by positivity
  have hh : 3 * width N m ≤ (N : ℤ) := by omega
  intro i hi
  exact hs.extended (v := step N m d i)
    ((coord hd.2.1 hi).trans hh) ((coord hd.2.2.1 hi).trans hh)
    ((coord hd.2.2.2 hi).trans hh)

lemma step_far (h : Large N) (m : ℕ) (hd : Direction N d) {i j : ℕ} (hij : i ≠ j) :
    2 * (scale N : ℤ)^m < |(step N m d i - step N m d j).1| := by
  have h0 : 0 < scale N := lt_of_lt_of_le (by decide) h.scale_four
  have hp : 0 < (scale N : ℤ)^m := by positivity
  have hij' : (i : ℤ) - j ≠ 0 := by omega
  have ha := Int.one_le_abs (mul_ne_zero hij' hd.1)
  have he : (step N m d i - step N m d j).1 =
      ((i : ℤ) - j) * d.1 * (3 * (scale N : ℤ)^m) := by
    simp only [step, move, Prod.fst_sub]
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3 * (scale N : ℤ)^m)]
  exact lt_of_lt_of_le (by omega : 2 * (scale N : ℤ)^m < 3 * (scale N : ℤ)^m)
    (le_mul_of_one_le_left (by positivity) ha)

lemma step_close (h : Large N) (hm : 1 ≤ m) (hd : Direction N d)
    {i j : ℕ} (hi : i < trials N) (hj : j < trials N) :
    (scale N : ℤ)^m + |(step N m d i - step N m d j).1| ≤ (scale N : ℤ)^(2*m) := by
  refine le_trans ?_ (budget h hm)
  rw [Prod.fst_sub, two_mul (3 * width N m)]
  exact add_le_add_right ((abs_sub _ _).trans
    (add_le_add (coord hd.2.1 hi) (coord hd.2.1 hj))) _

def joined (B : Finset ℤ) (t : ℤ) : Finset ℤ := B ∪ B.image (· + t)

variable {B : Finset ℤ} {t : ℤ}

private lemma separate (hs : Small N B) (ht : 2 * (scale N : ℤ)^B.card < |t|) :
    Disjoint B (B.image (· + t)) := by
  refine disjoint_left.mpr ?_
  intro y hy hy'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
  have h1 := abs_le.mp (hs x hx)
  have h2 := abs_le.mp (hs (x+t) hy)
  exact (not_le.mpr ht) (abs_le.mpr (by omega))

lemma joined_card (hs : Small N B) (ht : 2 * (scale N : ℤ)^B.card < |t|) :
    (joined B t).card = 2 * B.card := by
  rw [joined, card_union_of_disjoint (separate hs ht),
    card_image_of_injective _ (fun _ _ h => add_right_cancel h), two_mul]

lemma joined_small (hs : Small N B) (ht : 2 * (scale N : ℤ)^B.card < |t|)
    (hw : (scale N : ℤ)^B.card + |t| ≤ (scale N : ℤ)^(2 * B.card)) :
    Small N (joined B t) := by
  intro x hx
  rw [joined_card hs ht]
  rcases mem_union.mp hx with hx | hx
  · exact (hs x hx).trans ((le_add_of_nonneg_right (abs_nonneg t)).trans hw)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (abs_add_le _ _).trans ((add_le_add_left (hs _ hy) _).trans hw)

lemma joined_eval (hs : Small N B) (ht : 2 * (scale N : ℤ)^B.card < |t|)
    (ν : ℤ → ℝ) (x : ℤ) :
    centered ν (joined B t) x = centered ν B x * centered ν B (x+t) := by
  unfold centered
  rw [joined, prod_union (separate hs ht),
    prod_image (fun _ _ _ _ h => add_right_cancel h)]
  simp only [add_comm _ t, add_left_comm, add_assoc]

end
end Dg03.VdC
