import Conjectures.TriangleLogSaving.Hd01.CellMass

-- ProjFit
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

abbrev Label := ℕ × ℕ
abbrev Labels (α : Type) := Fin 4 → α → Label
abbrev Slot := Σ _ : Fin 4, Label

def keys (T : Finset α) (l : Labels α) : Finset Slot :=
  univ.sigma (fun i => T.image (l i))

def ind (l : Labels α) (k : Slot) (e : α) : ℝ := if l k.1 e = k.2 then 1 else 0

def proj (T : Finset α) (l : Labels α) : α → α → ℝ :=
  (kernel_exists T (ind l) (keys T l)).choose

theorem pk (T : Finset α) (l : Labels α) :
    Kernel T (ind l) (keys T l) (proj T l) :=
  (kernel_exists T (ind l) (keys T l)).choose_spec

def fit (T : Finset α) (l : Labels α) (u : α → ℝ) := act T (proj T l) u

def err (T : Finset α) (l : Labels α) (u : α → ℝ) (e : α) : ℝ :=
  u e - fit T l u e

theorem dot_ind (T : Finset α) (l : Labels α) (w : α → ℝ) (k : Slot) :
    dot T (ind l k) w = ∑ e ∈ T.filter (fun e => l k.1 e = k.2), w e := by
  simp only [dot, ind, sum_filter, ite_mul, one_mul, zero_mul]

theorem err_orth (T : Finset α) (l : Labels α) (u : α → ℝ) (k : Slot) :
    dot T (ind l k) (err T l u) = 0 := by
  by_cases hk : k.2 ∈ T.image (l k.1)
  · rw [dot_comm]
    exact (pk T l).orth u k (mem_sigma.mpr ⟨mem_univ _,hk⟩)
  · rw [dot_ind]
    refine sum_eq_zero fun e he => ?_
    obtain ⟨he',he''⟩ := mem_filter.mp he
    exact (hk (mem_image.mpr ⟨e,he',he''⟩)).elim

theorem err_zero (T : Finset α) (l : Labels α) (u : α → ℝ) (i : Fin 4) (x : Label) :
    ∑ e ∈ T.filter (fun e => l i e = x), err T l u e = 0 :=
  (dot_ind T l (err T l u) ⟨i,x⟩).symm.trans (err_orth T l u _)

theorem fit_orth (T S : Finset α) (l : Labels α) (u v : α → ℝ) :
    dot T (fit S l u) (err T l v) = 0 :=
  built_act S (proj S l) (pk S l).symm (pk S l).built u T (err T l v)
    (fun k _ => err_orth T l v k)

theorem row_inner (T : Finset α) (l : Labels α) (e : α) (he : e ∈ T) :
    dot T (proj T l e) (proj T l e) = proj T l e e := by
  classical
  let v := fun f => (if f = e then (1 : ℝ) else 0) - proj T l e f
  have hz : ∀ k ∈ keys T l, dot T (ind l k) v = 0 := by
    intro k hk
    rw [dot_comm]
    dsimp only [v]
    rw [dot_sub]
    exact sub_eq_zero.mpr (by
      rw [show dot T (proj T l e) (ind l k) = ind l k e from (pk T l).fixes k hk e he]
      simp [dot, ite_mul, he])
  have h := (pk T l).built e T v hz
  rw [dot_comm] at h
  dsimp only [v] at h
  rw [dot_sub] at h
  have h' := (sub_eq_zero.mp h).symm
  simpa [dot, ite_mul, he] using h'

theorem err_sq (T : Finset α) (l : Labels α) (u : α → ℝ) :
    ∑ e ∈ T, (err T l u e)^2 = ∑ e ∈ T, err T l u e * u e := by
  have h := fit_orth T T l u u
  calc
    _ = dot T (fun e => u e - fit T l u e) (err T l u) := by simp only [dot, err, sq]
    _ = _ := by rw [dot_sub, h, sub_zero, dot_comm]; rfl

theorem least_sq (T : Finset α) (l : Labels α) (u v : α → ℝ)
    (h : dot T v (err T l u) = 0) :
    ∑ e ∈ T, (err T l u e)^2 ≤ ∑ e ∈ T, (u e - v e)^2 := by
  have hh := fit_orth T T l u u
  calc
    _ = ∑ e ∈ T, ((err T l u e)^2 +
        2 * ((fit T l u e) * err T l u e - v e * err T l u e)) := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      change _ = _ + 2 * (dot T (fit T l u) (err T l u) - dot T v (err T l u))
      rw [hh,h]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun e _ => ?_
      simp only [err]
      nlinarith only [sq_nonneg (fit T l u e - v e)]

theorem least_zero (T : Finset α) (l : Labels α) (u : α → ℝ) :
    ∑ e ∈ T, (err T l u e)^2 ≤ ∑ e ∈ T, (u e)^2 := by
  simpa using least_sq T l u (fun _ => 0) (by simp [dot])

theorem least_other (T S : Finset α) (l : Labels α) (u : α → ℝ) :
    ∑ e ∈ T, (err T l u e)^2 ≤ ∑ e ∈ T, (err S l u e)^2 :=
  least_sq T l u (fit S l u) (fit_orth T S l u u)

end HD01.Proj
end
end

-- ProjMeans
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

abbrev fibre (T : Finset α) (l : Labels α) (i : Fin 4) (x : Label) :=
  T.filter (fun e => l i e = x)

abbrev freq (T : Finset α) (l : Labels α) (i : Fin 4) (x : Label) : ℝ :=
  (fibre T l i x).card

def meanRow (T : Finset α) (l : Labels α) (e : α) (i : Fin 4) (f : α) : ℝ :=
  ind l ⟨i, l i e⟩ f / freq T l i (l i e)

def means (T : Finset α) (l : Labels α) (e f : α) : ℝ :=
  ∑ i, meanRow T l e i f

theorem freq_pos (T : Finset α) (l : Labels α) (e : α) (he : e ∈ T) (i : Fin 4) :
    0 < freq T l i (l i e) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩)

theorem fibre_sum (T : Finset α) (l : Labels α) (u : α → ℝ) (i : Fin 4) :
    ∑ x ∈ T.image (l i), ∑ f ∈ fibre T l i x, u f = ∑ f ∈ T, u f :=
  sum_fiberwise_of_maps_to (fun _ hf => mem_image_of_mem _ hf) u

theorem freq_sum (T : Finset α) (l : Labels α) (i : Fin 4) :
    ∑ x ∈ T.image (l i), freq T l i x = T.card := by
  simpa [freq] using (fibre_sum T l (fun _ => 1) i)

theorem dot_mean (T : Finset α) (l : Labels α) (e : α) (i : Fin 4) (u : α → ℝ) :
    dot T (meanRow T l e i) u =
      (∑ f ∈ fibre T l i (l i e), u f) / freq T l i (l i e) := by
  rw [show (∑ f ∈ fibre T l i (l i e), u f) = dot T (ind l ⟨i,l i e⟩) u
      from (dot_ind T l u ⟨i,l i e⟩).symm]
  simp only [dot, meanRow, sum_div, div_mul_eq_mul_div]

theorem dot_means (T : Finset α) (l : Labels α) (e : α) (u : α → ℝ) :
    dot T (means T l e) u = ∑ i, dot T (meanRow T l e i) u := by
  simp only [dot, means, sum_mul]
  rw [sum_comm]

theorem mean_diag (T : Finset α) (l : Labels α) (e : α) (i : Fin 4) :
    meanRow T l e i e = 1 / freq T l i (l i e) := by
  simp [meanRow, ind]

theorem trace_means (T : Finset α) (l : Labels α) :
    ∑ e ∈ T, means T l e e = (keys T l).card := by
  simp only [means, keys, card_sigma, Nat.cast_sum, mean_diag]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← fibre_sum T l _ i]
  calc
    _ = ∑ _ ∈ T.image (l i), (1 : ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      have h := (freq_pos T l e he i).ne'
      calc
        _ = ∑ _ ∈ fibre T l i (l i e), (1 : ℝ) / freq T l i (l i e) := by
          exact sum_congr rfl fun f hf => by rw [(mem_filter.mp hf).2]
        _ = 1 := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
          exact div_self h
    _ = _ := by simp

theorem proj_mean (T : Finset α) (l : Labels α) (e : α) (he : e ∈ T) :
    dot T (means T l e) (proj T l e) = means T l e e := by
  rw [dot_means]
  refine sum_congr rfl fun i _ => ?_
  rw [dot_mean, mean_diag]
  have h := (pk T l).fixes ⟨i,l i e⟩
    (mem_sigma.mpr ⟨mem_univ _, mem_image_of_mem _ he⟩) e he
  dsimp only [act] at h
  rw [dot_comm, dot_ind] at h
  simp only [ind, ite_true] at h
  rw [h]

theorem mean_sq (T : Finset α) (l : Labels α) (e : α) (he : e ∈ T) (i : Fin 4) :
    dot T (meanRow T l e i) (meanRow T l e i) = meanRow T l e i e := by
  rw [dot_mean, mean_diag]
  have h : (∑ f ∈ fibre T l i (l i e), meanRow T l e i f) = 1 := by
    calc
      _ = ∑ _ ∈ fibre T l i (l i e), (1 : ℝ) / freq T l i (l i e) := by
        exact sum_congr rfl fun f hf => by simp [meanRow, ind, (mem_filter.mp hf).2]
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
        exact div_self (freq_pos T l e he i).ne'
  rw [h]

def Joint (T : Finset α) (l : Labels α) (c : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ x y,
    ((T.filter (fun e => l i e = x ∧ l j e = y)).card : ℝ) ≤ c * freq T l i x * freq T l j y

theorem mean_cross (T : Finset α) (l : Labels α) (c : ℝ) (h : Joint T l c)
    (e : α) (he : e ∈ T) (i j : Fin 4) (hij : i ≠ j) :
    dot T (meanRow T l e i) (meanRow T l e j) ≤ c := by
  rw [dot_mean, div_le_iff₀ (freq_pos T l e he i)]
  simp only [meanRow, ind, ← sum_div, sum_boole, fibre, filter_filter]
  rw [div_le_iff₀ (freq_pos T l e he j)]
  exact h i j hij _ _

end HD01.Proj
end
end

-- ProjTrace
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

/-- Squared length of one row after subtracting the sum of the four means. -/
def rowCost (T : Finset α) (l : Labels α) (e : α) : ℝ :=
  ∑ f ∈ T, (proj T l e f - means T l e f)^2

theorem rowCost_nonneg (T : Finset α) (l : Labels α) (e : α) :
    0 ≤ rowCost T l e := sum_nonneg fun _ _ => sq_nonneg _

private theorem mean_one (T : Finset α) (l : Labels α) (c : ℝ) (h : Joint T l c)
    (e : α) (he : e ∈ T) (i : Fin 4) :
    dot T (means T l e) (meanRow T l e i) ≤ meanRow T l e i e + 3*c := by
  rw [dot_means]
  calc
    _ ≤ ∑ j : Fin 4, ((if j = i then meanRow T l e i e - c else 0) + c) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst j
        rw [mean_sq T l e he i, ite_eq_left rfl, sub_add_cancel]
      · rw [ite_eq_right hji, zero_add]
        exact mean_cross T l c h e he j i hji
    _ = _ := by
      rw [sum_add_distrib]
      simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
      ring

theorem means_sq (T : Finset α) (l : Labels α) (c : ℝ) (h : Joint T l c)
    (e : α) (he : e ∈ T) :
    dot T (means T l e) (means T l e) ≤ means T l e e + 12*c := by
  rw [dot_means]
  calc
    _ ≤ ∑ i, (meanRow T l e i e + 3*c) := by
      refine sum_le_sum fun i _ => ?_
      rw [dot_comm]
      exact mean_one T l c h e he i
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold means
      norm_num
      ring

theorem rowCost_le (T : Finset α) (l : Labels α) (c : ℝ) (h : Joint T l c)
    (e : α) (he : e ∈ T) :
    rowCost T l e ≤ proj T l e e - means T l e e + 12*c := by
  let v := fun f => proj T l e f - means T l e f
  have h1 : dot T (proj T l e) v = proj T l e e - means T l e e := by
    rw [dot_comm, dot_sub, row_inner T l e he, proj_mean T l e he]
  have h2 : dot T (means T l e) v =
      means T l e e - dot T (means T l e) (means T l e) := by
    rw [dot_comm, dot_sub, dot_comm T (proj T l e), proj_mean T l e he]
  have h3 : rowCost T l e = dot T v v := by simp only [rowCost, dot, sq, v]
  rw [h3, dot_sub, h1, h2]
  linarith only [means_sq T l c h e he]

theorem totalCost_le (T : Finset α) (l : Labels α) (c : ℝ) (h : Joint T l c) :
    ∑ e ∈ T, rowCost T l e ≤ 12*c*T.card := by
  calc
    _ ≤ ∑ e ∈ T, (proj T l e e - means T l e e + 12*c) :=
      sum_le_sum (fun e he => rowCost_le T l c h e he)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, trace_means, sum_const, nsmul_eq_mul]
      linarith only [(pk T l).trace_le]

def Sparse (T : Finset α) (l : Labels α) (u : α → ℝ) (τ : ℝ) : Prop :=
  ∀ i x, ∑ f ∈ fibre T l i x, u f ≤ 2*τ*freq T l i x

theorem sparse_total (T : Finset α) (l : Labels α) (u : α → ℝ) (τ : ℝ)
    (h : Sparse T l u τ) : ∑ f ∈ T, u f ≤ 2*τ*T.card := by
  rw [← fibre_sum T l _ 0]
  calc
    _ ≤ ∑ x ∈ T.image (l 0), 2*τ*freq T l 0 x := sum_le_sum fun x _ => h 0 x
    _ = _ := by rw [← mul_sum, freq_sum]

theorem sparse_means (T : Finset α) (l : Labels α) (u : α → ℝ) (τ : ℝ)
    (h : Sparse T l u τ) (e : α) (he : e ∈ T) :
    dot T (means T l e) u ≤ 8*τ := by
  rw [dot_means]
  calc
    _ ≤ ∑ _ : Fin 4, 2*τ := by
      refine sum_le_sum fun i _ => ?_
      rw [dot_mean, div_le_iff₀ (freq_pos T l e he i)]
      exact h i _
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

end HD01.Proj
end
end

-- ProjLoss
section
open Finset
noncomputable section
namespace HD01.Proj

variable {α : Type}

abbrev Weights := Fin 4 → Label → ℝ
abbrev Tests (α : Type) := Label → α → ℝ

def loss (T : Finset α) (l : Labels α) (F : Finset Label) (W : Tests α) : ℝ :=
  ∑ a ∈ F, ∑ e ∈ T, (err T l (W a) e)^2

def penalty (T : Finset α) (l : Labels α) (μ : Weights) : ℝ :=
  ∑ i, ∑ x ∈ T.image (l i), μ i x

def objective (N : ℝ) (l : Labels α) (μ : Weights) (F : Finset Label)
    (W : Tests α) (T : Finset α) : ℝ :=
  loss T l F W + 100*(N - T.card) + N*penalty T l μ

theorem loss_nonneg (T : Finset α) (l : Labels α) (F : Finset Label) (W : Tests α) :
    0 ≤ loss T l F W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem penalty_nonneg (T : Finset α) (l : Labels α) (μ : Weights)
    (hμ : ∀ i x, 0 ≤ μ i x) : 0 ≤ penalty T l μ :=
  sum_nonneg fun i _ => sum_nonneg fun x _ => hμ i x

theorem penalty_mono {S T : Finset α} (h : S ⊆ T) (l : Labels α) (μ : Weights)
    (hμ : ∀ i x, 0 ≤ μ i x) : penalty S l μ ≤ penalty T l μ :=
  sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (image_mono _ h) (fun x _ _ => hμ i x)

theorem binary_sq {z : ℝ} (h : z = 0 ∨ z = 1) : z^2 = z := by
  rcases h with rfl | rfl <;> norm_num

theorem binary_nonneg {z : ℝ} (h : z = 0 ∨ z = 1) : 0 ≤ z := by
  rw [← binary_sq h]
  exact sq_nonneg _

theorem objective_full (T : Finset α) (l : Labels α) (μ : Weights)
    (F : Finset Label) (W : Tests α)
    (hm : ∀ i, ∑ x ∈ T.image (l i), μ i x ≤ 1)
    (hb : ∀ a ∈ F, ∀ e ∈ T, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ T, ∑ a ∈ F, W a e ≤ 1) :
    objective T.card l μ F W T ≤ 5*T.card := by
  have hp : penalty T l μ ≤ 4 := by
    calc
      _ ≤ ∑ _ : Fin 4, (1 : ℝ) := sum_le_sum (fun i _ => hm i)
      _ = _ := by simp
  have hl : loss T l F W ≤ T.card := by
    calc
      _ ≤ ∑ a ∈ F, ∑ e ∈ T, (W a e)^2 := sum_le_sum fun a _ => least_zero T l (W a)
      _ = ∑ e ∈ T, ∑ a ∈ F, W a e := by
        rw [sum_comm]
        exact sum_congr rfl fun e he => sum_congr rfl fun a ha => binary_sq (hb a ha e he)
      _ ≤ ∑ _ ∈ T, (1 : ℝ) := sum_le_sum hd
      _ = _ := by simp
  unfold objective
  linarith only [hl, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) T.card)]

theorem loss_mono {S T : Finset α} (h : S ⊆ T) (l : Labels α)
    (F : Finset Label) (W : Tests α) : loss S l F W ≤ loss T l F W :=
  sum_le_sum fun a _ => (least_other S T l (W a)).trans
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _))

theorem loss_erase [DecidableEq α] (T : Finset α) (l : Labels α)
    (F : Finset Label) (W : Tests α) (a : Label) (ha : a ∈ F) (e : α) (he : e ∈ T) :
    loss (T.erase e) l F W + (err T l (W a) e)^2 ≤ loss T l F W := by
  have h : (err T l (W a) e)^2 ≤ ∑ b ∈ F, (err T l (W b) e)^2 :=
    single_le_sum (f := fun b => (err T l (W b) e)^2) (fun _ _ => sq_nonneg _) ha
  refine (add_le_add le_rfl h).trans ?_
  unfold loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  exact (add_le_add_left (least_other (T.erase e) T l (W b)) _).trans_eq
    (sum_erase_add T (fun f => (err T l (W b) f)^2) he)

theorem penalty_drop {S T : Finset α} (h : S ⊆ T) (l : Labels α) (μ : Weights)
    (hμ : ∀ i x, 0 ≤ μ i x) (i : Fin 4) (x : Label) (hx : x ∈ T.image (l i))
    (hx' : x ∉ S.image (l i)) : μ i x ≤ penalty T l μ - penalty S l μ := by
  unfold penalty
  rw [← sum_sub_distrib]
  have hsub : S.image (l i) ⊆ (T.image (l i)).erase x :=
    fun y hy => mem_erase.mpr ⟨fun hxy => hx' (hxy ▸ hy), image_mono _ h hy⟩
  refine le_trans ?_ (single_le_sum (f := fun j =>
      (∑ y ∈ T.image (l j), μ j y) - ∑ y ∈ S.image (l j), μ j y)
      (fun j _ => sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg
        (image_mono _ h) (fun y _ _ => hμ j y))) (mem_univ i))
  rw [le_sub_iff_add_le, add_comm]
  exact (add_le_add (sum_le_sum_of_subset_of_nonneg hsub
    (fun y _ _ => hμ i y)) le_rfl).trans_eq (sum_erase_add _ _ hx)

end HD01.Proj
end
end
