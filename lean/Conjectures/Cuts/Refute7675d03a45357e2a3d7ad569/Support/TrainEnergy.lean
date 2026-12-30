import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Common

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

namespace TrainAux

variable {N L H d r m : ℕ} {g : Seq} {Z : ℝ} {o : ℕ → ℕ}

theorem three_mass (hl : 3*d ≤ L) (hb : mass g d = 0) : mass (three d g) L = 0 := by
  have step (a : ℕ) (ha : a+d ≤ L) : mass (slide a d g) L = 0 := by
    simpa only [mass, mul_one] using (slide_eval ha g (fun _ => 1)).trans
      (by simpa only [mass, mul_one] using hb : (∑ i ∈ Icc 1 d, g i * (1 : ℝ)) = 0)
  change (∑ i ∈ Icc 1 L, (slide 0 d g i - slide (2*d) d g i)) = 0
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr ((step 0 (by omega)).trans (step (2*d) (by omega)).symm)

/- The change of variables for a translated window and its energy follows
   Conjectures.TriangleLogSaving.H1. Here the offsets may have different gaps. -/
private theorem shift_window {a : ℕ} (ha : a+d ≤ N) (g : Seq) (h x : ℕ) :
    D (slide a d g) N h x = D g d h (x-a) := by
  unfold D slide
  rw [← sum_filter]
  refine sum_bij (fun i _ => i-a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    simp only [mem_filter, mem_Ioc] at hi ⊢
    omega
  · intro i hi j hj he
    simp only [mem_filter, mem_Ioc] at hi hj
    omega
  · intro i hi
    rw [mem_Ioc] at hi
    exact ⟨i+a, mem_filter.mpr ⟨mem_Ioc.mpr (by omega), by omega⟩, by omega⟩

private theorem shifted_bound {h : ℕ} {E : ℝ}
    (hg : ∀ T : Finset ℕ, (∑ x ∈ T, (D g d h x)^2) ≤ E) (a : ℕ) (s : Finset ℕ) :
    (∑ x ∈ s, (D g d h (x-a))^2) ≤ E := by
  let t := s.filter fun x => a < x
  have he : (∑ x ∈ t, (D g d h (x-a))^2) = ∑ x ∈ s, (D g d h (x-a))^2 := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hxt
    have hxa : x ≤ a := le_of_not_gt fun hlt => hxt (mem_filter.mpr ⟨hx,hlt⟩)
    simp [D, Nat.sub_eq_zero_of_le hxa]
  rw [← he]
  have hinj : Set.InjOn (fun x => x-a) (↑t : Set ℕ) := by
    intro x hx y hy hxy
    have h₁ : a < x := (mem_filter.mp hx).2
    have h₂ : a < y := (mem_filter.mp hy).2
    change x-a = y-a at hxy
    omega
  have hh := hg (t.image fun x => x-a)
  rw [sum_image hinj] at hh
  exact hh

theorem three_energy (hl : 3*d ≤ L) (hg : Packet m d Z g) {h : ℕ} (hh : 1 ≤ h)
    (T : Finset ℕ) : (∑ x ∈ T, (D (three d g) L h x)^2) ≤
      4000 * Z^2 * min (h:ℝ) (d:ℝ) := by
  have hi (x : ℕ) : D (three d g) L h x = D g d h (x-0) - D g d h (x-2*d) := by
    rw [← shift_window (N := L) (a := 0) (by omega),
      ← shift_window (N := L) (a := 2*d) (by omega)]
    simp only [D, three, Pi.sub_apply, sum_sub_distrib]
  have hmin : min (h:ℝ) ((d:ℝ) / 2^(10*m)) ≤ min (h:ℝ) (d:ℝ) := by
    refine min_le_min le_rfl (div_le_self (Nat.cast_nonneg _) ?_)
    exact one_le_pow₀ (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hmin (show 0 ≤ 1000 * Z^2 by positivity)
  calc
    _ ≤ ∑ x ∈ T, 2 * (D g d h (x-0))^2 + ∑ x ∈ T, 2 * (D g d h (x-2*d))^2 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [hi]
      nlinarith only [sq_nonneg (D g d h (x-0) + D g d h (x-2*d))]
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum]
      linarith only [hmul, shifted_bound (hg.en h hh) 0 T, shifted_bound (hg.en h hh) (2*d) T]

private theorem live_card (ho : Seating N L H o) (x : ℕ) :
    ((range (2*H)).filter fun j => x ∈ Ioc (o j) (o j+L)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_filter, mem_range, mem_Ioc] at hi hj
  rcases lt_trichotomy i j with h|h|h
  · have := ho.sep i j h hj.1
    omega
  · exact h
  · have := ho.sep j i h hi.1
    omega

private def edges (o : ℕ → ℕ) (L H h x : ℕ) :=
    ((range (2*H)).filter fun j => x ∈ Ioc (o j) (o j+L)) ∪
      ((range (2*H)).filter fun j => x-h ∈ Ioc (o j) (o j+L))

private theorem edges_card (ho : Seating N L H o) (h x : ℕ) :
    ((edges o L H h x).card : ℝ) ≤ 2 := by
  have : (edges o L H h x).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (live_card ho x) (live_card ho (x-h)))
  exact_mod_cast this

private theorem edges_sub (o : ℕ → ℕ) (L H h x : ℕ) :
    edges o L H h x ⊆ range (2*H) :=
  union_subset (filter_subset _ _) (filter_subset _ _)

/-- A balanced cell contributes to a window only if the cell contains
one of the two endpoints. Thus only two summands can survive. -/
private theorem grid_window (ho : Seating N L H o) (hb : mass g L = 0) (h x : ℕ) :
    D (grid (range (2*H)) o L g) N h x =
      ∑ j ∈ edges o L H h x, D g L h (x-o j) := by
  have hem (j : ℕ) (hj : j ∈ range (2*H)) (hne : j ∉ edges o L H h x) :
      D g L h (x-o j) = 0 := by
    simp only [edges, mem_union, mem_filter, hj, true_and, mem_Ioc] at hne
    by_cases hem : min (x-o j) L ≤ x-o j-h
    · have hs : Ioc (x-o j-h) (min (x-o j) L) = ∅ := by
        ext i
        simp only [mem_Ioc, notMem_empty, iff_false]
        omega
      simp [D, hs]
    · have hs : Ioc (x-o j-h) (min (x-o j) L) = Icc 1 L := by
        ext i
        rw [mem_Ioc, mem_Icc]
        omega
      rw [D, hs]
      exact hb
  rw [sum_subset (edges_sub o L H h x) hem]
  unfold D grid
  rw [sum_comm]
  exact sum_congr rfl fun j hj => shift_window (ho.fit j (mem_range.mp hj)) g h x

private theorem grid_energy_general (ho : Seating N L H o) (hb : mass g L = 0)
    {E : ℝ} {h : ℕ} (hg : ∀ T : Finset ℕ, (∑ x ∈ T, (D g L h x)^2) ≤ E) (T : Finset ℕ) :
    (∑ x ∈ T, (D (grid (range (2*H)) o L g) N h x)^2) ≤
      2 * ((2*H:ℕ):ℝ) * E := by
  have hstep (x : ℕ) : (D (grid (range (2*H)) o L g) N h x)^2 ≤
      2 * ∑ j ∈ range (2*H), (D g L h (x-o j))^2 := by
    rw [grid_window ho hb]
    have hsq := sum_mul_sq_le_sq_mul_sq (edges o L H h x)
      (fun _ => (1:ℝ)) (fun j => D g L h (x-o j))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hsq
    exact hsq.trans (mul_le_mul (edges_card ho h x)
      (sum_le_sum_of_subset_of_nonneg (edges_sub o L H h x)
        (fun _ _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  refine (sum_le_sum (fun x (_ : x ∈ T) => hstep x)).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range (2*H)) (fun j _ => shifted_bound hg (o j) T))

private theorem three_small (hg : Packet m d Z g) (i : ℕ) : |three d g i| ≤ 1 := by
  have hs (a : ℕ) : |slide a d g i| ≤ (1:ℝ)/4 := by
    unfold slide
    split
    · exact hg.small _ (mem_Icc.mpr (by omega))
    · norm_num
  exact (abs_sub (slide 0 d g i) (slide (2*d) d g i)).trans
    ((add_le_add (hs 0) (hs (2*d))).trans (by norm_num))

theorem train_mass_le (hl : L = 3*d+3*r) (hd : 100*r ≤ d) (ho : Seating N L H o)
    (hg : Packet m d Z g) (x : ℕ) (hx : x ≤ N) : |mass (train L H d o g) x| ≤ 10 * d := by
  have he : mass (train L H d o g) x = D (train L H d o g) N x x := by
    have hI : Ioc (x-x) (min x N) = Icc 1 x := by
      ext i
      rw [mem_Ioc, mem_Icc]
      omega
    rw [D, hI]
    rfl
  have hstep (j : ℕ) : |D (three d g) L x (x-o j)| ≤ L := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ (fun i => |three d g i|) 1
      (fun i _ => three_small hg i)).trans ?_
    rw [nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact Nat.cast_le.mpr (by omega)
  rw [he, train, grid_window ho (three_mass (by omega) hg.bal)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (L:ℝ) (fun j _ => hstep j)).trans ?_
  rw [nsmul_eq_mul]
  have hL : (L:ℝ) ≤ 5*d := by exact_mod_cast (show L ≤ 5*d by omega)
  exact (mul_le_mul_of_nonneg_right (edges_card ho x x) (Nat.cast_nonneg L)).trans
    (by linarith only [hL])

theorem train_energy (hl : 3*d ≤ L) (ho : Seating N L H o) (hg : Packet m d Z g)
    (p : Bool) (h : ℕ) (hh : 1 ≤ h) :
    (∑ x ∈ Icc 1 (2*N), (D (dir N (train L H d o g) p) N h x)^2) ≤
      1000000 * ((2*H:ℕ):ℝ) * Z^2 * min (h:ℝ) (d:ℝ) := by
  have he (T : Finset ℕ) : (∑ x ∈ T, (D (train L H d o g) N h x)^2) ≤
      1000000 * ((2*H:ℕ):ℝ) * Z^2 * min (h:ℝ) (d:ℝ) := by
    refine (grid_energy_general ho (three_mass hl hg.bal) (three_energy hl hg hh) T).trans ?_
    calc
      _ = 8000 * ((2*H:ℕ):ℝ) * Z^2 * min (h:ℝ) (d:ℝ) := by ring
      _ ≤ _ := by gcongr; norm_num
  cases p
  · exact he _
  · exact rev_energy he _

end TrainAux
end
end GS03Support
