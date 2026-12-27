import Conjectures.SampleCompression.QuadraticBound.RootEdges
import Conjectures.SampleCompression.QuadraticBound.Positive

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching.Prediction

open SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.RootEdges Finset

variable {n m d : ℕ} {H Z : Type*}

def mismatch (a b : Bool) : ℝ := if a = b then 0 else 1

def majority (i : Fin n) (w : Mask n → ℝ) (x : Mask n) : Bool :=
  if w (RootEdges.erase x i) ≤ w (Function.update x i true) then true else false

theorem majority_error (i : Fin n) (w : Mask n → ℝ) :
    ∑ x, w x * mismatch (x i) (majority i w x) = edge w i := by
  rw [pair_sum i, edge]
  apply sum_congr rfl
  intro x _
  cases hi : x i
  · have he : RootEdges.erase x i = x := by
      simpa only [RootEdges.erase, ← hi] using Function.update_eq_self i x
    have he' : RootEdges.erase (Function.update x i true) i = x := by
      unfold RootEdges.erase
      rw [Function.update_idem]
      exact he
    by_cases h : w x ≤ w (Function.update x i true)
    · simp [majority, he, he', h, mismatch]
    · simp [majority, he, he', h, mismatch, min_eq_right (le_of_not_ge h)]
  · simp

def setBit (g : Mask n) (i : Fin n) := Function.update g i true

theorem read_setBit (Y : H → Mask n) (g : Mask n) (i : Fin n) (x : H) :
    RootEdges.read Y (setBit g i) x = Function.update (RootEdges.read Y g x) i (Y x i) := by
  funext j
  by_cases h : j = i
  · subst j; simp [RootEdges.read, setBit]
  · simp [RootEdges.read, setBit, h]

theorem edge_nonneg (W : Mask n → ℝ) (hw : ∀ x, 0 ≤ W x) (i : Fin n) :
    0 ≤ edge W i := by
  apply sum_nonneg
  intro x _
  split
  · exact le_rfl
  · exact le_min (hw _) (hw _)

variable [Fintype H]

def guess (Y : H → Mask n) (w : H → ℝ) (g x : Mask n) (i : Fin n) :=
  if g i then x i else majority i (push w (RootEdges.read Y (setBit g i))) x

def loss (Y : H → Mask n) (w : H → ℝ) (g : Mask n) :=
  ∑ x, w x * ∑ i, mismatch (Y x i) (guess Y w g (RootEdges.read Y g x) i)

theorem loss_eq (Y : H → Mask n) (w : H → ℝ) (g : Mask n) :
    loss Y w g =
      ∑ i, if g i then 0 else edge (push w (RootEdges.read Y (setBit g i))) i := by
  simp only [loss, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases hi : g i
  · rw [← majority_error, push_sum]
    apply sum_congr rfl
    intro x _
    rw [read_setBit]
    simp [guess, hi, majority, RootEdges.erase]
    left
    congr 1
    have aux (p : Prop) [h : Decidable p] [k : Decidable p] : @ite Bool p h true false = @decide p k := by
      by_cases e : p <;> simp [e]
    exact aux _
  · simp [guess, hi, RootEdges.read, mismatch]

theorem total_edges {Y : H → Mask n} (hv : VC Y d)
    (w : H → ℝ) (hw : ∀ x, 0 ≤ w x) (g : Mask n) :
    ∑ i, edge (push w (RootEdges.read Y g)) i ≤ (d : ℝ) * ∑ x, w x := by
  have hsup (y : Mask n) (hy : push w (RootEdges.read Y g) y ≠ 0) : ∃ x, y = RootEdges.read Y g x := by
    by_contra! hn
    exact hy (sum_eq_zero fun x _ => ite_eq_right (hn x).symm)
  have hb := bound hv g _ (push_nonneg hw _) hsup
  rw [show (∑ x, push w (RootEdges.read Y g) x) = ∑ x, w x from mass_push w _] at hb
  exact hb

def positions (g : Mask n) : Finset (Fin n) := univ.filter fun i => g i
def width (g : Mask n) := (positions g).card

theorem width_sum (g : Mask n) : (width g : ℝ) = ∑ i, if g i then (1:ℝ) else 0 :=
  (sum_boole _ _).symm

theorem width_setBit {g : Mask n} {i : Fin n} (hi : g i = false) :
    width (setBit g i) = width g + 1 := by
  have he : positions (setBit g i) = insert i (positions g) := by
    ext j
    by_cases hj : j = i
    · subst j; unfold positions; rw [Finset.mem_filter]; simp [setBit]
    · unfold positions; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]; simp [setBit, hj]
  unfold width
  rw [he, card_insert_of_notMem]
  simp [positions, hi]

def layer (n m : ℕ) : Finset (Mask n) := univ.filter fun g => width g = m

theorem layer_nonempty (hm : m ≤ n) : (layer n m).Nonempty := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin n))) (by simpa using hm : m ≤ _)
  let g (i : Fin n) := decide (i ∈ S)
  have he : positions g = S := by ext i; simp [positions, g]
  exact ⟨g, by unfold layer; rw [Finset.mem_filter]; exact ⟨mem_univ _, by rw [width, he, hS]⟩⟩

theorem transfer_index (m : ℕ) (i : Fin n) (f : Mask n → ℝ) :
    ∑ g ∈ layer n m, (if g i then 0 else f (setBit g i)) =
      ∑ g ∈ layer n (m+1), (if g i then f g else 0) := by
  unfold layer
  rw [sum_filter, sum_filter, pair_sum i, pair_sum i (fun g =>
    if width g = m+1 then (if g i then f g else 0) else 0)]
  refine sum_congr rfl fun g _ => ?_
  cases hi : g i
  · have hw : width (Function.update g i true) = width g + 1 := width_setBit hi
    simp [hw, setBit]
  · simp

theorem transfer_layer (m : ℕ) (f : Mask n → Fin n → ℝ) :
    ∑ g ∈ layer n m, ∑ i, (if g i then 0 else f (setBit g i) i) =
      ∑ g ∈ layer n (m+1), ∑ i, (if g i then f g i else 0) := by
  rw [sum_comm, sum_comm (s := layer n (m+1))]
  exact sum_congr rfl fun i _ => transfer_index m i (fun g => f g i)

theorem layer_ratio (n m : ℕ) :
    ((n:ℝ)-m) * (layer n m).card = ((m:ℝ)+1) * (layer n (m+1)).card := by
  have h := transfer_layer (n := n) m (fun _ _ => (1:ℝ))
  have h₀ (g : Mask n) (hg : g ∈ layer n m) :
      ∑ i, (if g i then (0:ℝ) else 1) = (n:ℝ)-m := by
    have hw := (mem_filter.mp hg).2
    have he (i : Fin n) : (if g i then (0:ℝ) else 1) = 1 - (if g i then 1 else 0) := by
      cases g i <;> simp
    simp_rw [he]
    rw [sum_sub_distrib, ← width_sum, hw]
    simp
  have h₁ (g : Mask n) (hg : g ∈ layer n (m+1)) :
      ∑ i, (if g i then (1:ℝ) else 0) = (m:ℝ)+1 := by
    rw [← width_sum, (mem_filter.mp hg).2, Nat.cast_add, Nat.cast_one]
  rw [sum_congr rfl h₀, sum_congr rfl h₁, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at h
  rwa [mul_comm, mul_comm ((m:ℝ)+1)]

theorem loss_sum {Y : H → Mask n} (hv : VC Y d)
    (w : H → ℝ) (hw : ∀ x, 0 ≤ w x) (m : ℕ) :
    ∑ g ∈ layer n m, loss Y w g ≤
      ((layer n (m+1)).card : ℝ) * (d * ∑ h, w h) := by
  simp_rw [loss_eq]
  rw [transfer_layer m (fun g i => edge (push w (RootEdges.read Y g)) i),
    ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro g _
  apply le_trans _ (total_edges hv w hw g)
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact edge_nonneg _ (push_nonneg hw _) _

variable [Fintype Z] [DecidableEq Z]

def prediction (Y : H → Mask n) (z : H → Z) (w : H → ℝ)
    (g : Mask n) (h : H) : Mask n :=
  guess Y (cut w z (z h)) g (RootEdges.read Y g h)

def distance (x y : Mask n) : ℝ := ∑ i, mismatch (x i) (y i)

theorem distance_nonneg (x y : Mask n) : 0 ≤ distance x y :=
  sum_nonneg fun i _ => by unfold mismatch; split <;> norm_num

theorem sum_cell_loss (Y : H → Mask n) (z : H → Z) (w : H → ℝ) (g : Mask n) :
    ∑ h, w h * distance (Y h) (prediction Y z w g h) =
      ∑ a, loss Y (cut w z a) g := by
  unfold loss
  rw [sum_comm (s := (univ : Finset Z))]
  apply sum_congr rfl
  intro h _
  rw [sum_eq_single (z h)]
  · simp [distance, prediction, cut]
  · intro a _ hn
    simp [cut, Ne.symm hn]
  · simp

theorem common_predictor {Y : H → Mask n} (hv : VC Y d)
    (z : H → Z) (w : H → ℝ) (hw : ∀ x, 0 ≤ w x) (hm : m ≤ n) :
    ∃ g : Mask n, width g = m ∧
      ((m:ℝ)+1) * (∑ h, w h * distance (Y h) (prediction Y z w g h)) ≤
        ((n:ℝ)-m) * (d * ∑ h, w h) := by
  let D g := ∑ h, w h * distance (Y h) (prediction Y z w g h)
  have hs : ∑ g ∈ layer n m, D g ≤ (layer n (m+1)).card * (d * ∑ h, w h) := by
    unfold D
    simp_rw [sum_cell_loss]
    rw [sum_comm]
    have hb := sum_le_sum (s := (univ : Finset Z))
      (fun a _ => loss_sum hv (cut w z a) (cut_nonneg hw _ _) m)
    rw [← mul_sum, ← mul_sum, sum_comm (s := (univ : Finset Z)) (t := (univ : Finset H))] at hb
    simpa [cut] using hb
  have ht : ∑ g ∈ layer n m, ((m:ℝ)+1) * D g ≤
      ∑ _g ∈ layer n m, ((n:ℝ)-m) * (d * ∑ h, w h) := by
    rw [← mul_sum, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ ((n:ℝ)-m),
      layer_ratio, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨g,hg,hb⟩ := exists_le_of_sum_le (layer_nonempty hm) ht
  exact ⟨g, (mem_filter.mp hg).2, hb⟩

end SampleCompression.Teaching.Prediction
end
