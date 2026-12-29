import Conjectures.Collatz.InverseUniformGrowth.G051
section
 



noncomputable section

namespace Ternary.Critical.Observation

open Filter Finset
open scoped Topology

variable {ι : Type*} {w : ι → ℝ} {h : ℕ} {u : ℤ}

structure Probability (w : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : HasSum w 1

def readW (n : ℕ) (x : ℤ) : ℝ :=
  if hx : ¬3 ∣ x then W n ⟨x,hx⟩ else 0

@[simp] theorem readW_target (n : ℕ) (x : Target) : readW n x.val = W n x := by
  simp [readW,x.property]

theorem readW_eq (n : ℕ) {x : ℤ} (hx : ¬3 ∣ x) : readW n x = W n ⟨x,hx⟩ := by
  exact dite_eq_left hx

def average (w : ι → ℝ) (c : ι → ℤ) (n : ℕ) (x : ℤ) : ℝ :=
  ∑' i, w i * readW n (x+c i)

def Observed (w : ι → ℝ) (c : ι → ℤ) (h : ℕ) (u : ℤ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] →
    a ≤ average w c n x ∧ average w c n x ≤ b

theorem unit_add {x c : ℤ} (hh : 1 ≤ h) (hc : ¬3 ∣ u+c)
    (hx : x ≡ u [ZMOD (3:ℤ)^h]) : ¬3 ∣ x+c := by
  have he := (hx.of_dvd (dvd_pow_self (3:ℤ) (by omega : h ≠ 0))).add_right c
  exact fun h' => hc (he.dvd_iff.mp h')

theorem nonneg (n : ℕ) (x : ℤ) : 0 ≤ readW n x := by
  unfold readW
  split
  · exact (W_pos _ _).le
  · exact le_rfl

theorem average_sum (hw : Probability w) (c : ι → ℤ) (n : ℕ) (x : ℤ) :
    HasSum (fun i => w i*readW n (x+c i)) (average w c n x) := by
  obtain ⟨a,b,ha,hab⟩ := W_level_bounds n
  have hb := hab.upper_pos ha
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw.nonneg _) (nonneg _ _))
    ?_ (hw.total.mul_right b).summable
  intro i
  refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg _)
  unfold readW
  split
  · exact (hab _).2
  · exact hb.le

theorem average_atom (hw : Probability w) (c : ι → ℤ) (n : ℕ) (x : ℤ) (i : ι) :
    w i * readW n (x+c i) ≤ average w c n x :=
  (average_sum hw c n x).summable.le_tsum i
    (fun j _ => mul_nonneg (hw.nonneg j) (nonneg _ _))

theorem some_atom (hw : Probability w) : ∃ i, 0 < w i := by
  by_contra! he
  have h := hasSum_le he hw.total (hasSum_zero (α := ℝ))
  norm_num at h

theorem of_meanBounds {c : ι → ℤ} (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (hm : MeanBounds) : Observed w c h u := by
  obtain ⟨a,b,ha,hb⟩ := hm
  refine ⟨a,b,ha,Eventually.of_forall ?_⟩
  intro n x hx
  have hv (i : ι) : a ≤ readW n (x+c i) ∧ readW n (x+c i) ≤ b := by
    rw [readW_eq _ (unit_add hh (hc i) hx)]
    exact hb _ _
  have h1 := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hv i).1 (hw.nonneg i))
    (hw.total.mul_right a) (average_sum hw c n x)
  have h2 := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hv i).2 (hw.nonneg i))
    (average_sum hw c n x) (hw.total.mul_right b)
  simpa only [one_mul] using And.intro h1 h2

theorem finite_mass (hw : Probability w) {a H : ℝ} (ha : 0 < a) :
    ∃ S : Finset ι, H < (∑ i ∈ S, w i)*H+a/2 := by
  have hsum : Tendsto (fun S : Finset ι => ∑ i ∈ S, w i) atTop (𝓝 1) := hw.total
  have ht := (hsum.mul_const H).add_const (a/2)
  exact (ht.eventually (lt_mem_nhds (by linarith : H < 1*H+a/2))).exists

 
theorem finite_selection (hw : Probability w) {a H : ℝ} (ha : 0 < a) (hH : 0 < H) :
    ∃ S : Finset ι, S.Nonempty ∧ ∀ f : ι → ℝ, ∀ y : ℝ,
      HasSum (fun i => w i*f i) y → (∀ i, f i ≤ H) → a ≤ y →
      ∃ i ∈ S, a/2 ≤ f i := by
  classical
  obtain ⟨S,hS⟩ := finite_mass (H := H) hw ha
  obtain ⟨i,_⟩ := some_atom hw
  let R := insert i S
  have hR : H < (∑ j ∈ R, w j)*H+a/2 := by
    apply lt_of_lt_of_le hS
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (subset_insert i S) (fun j _ _ => hw.nonneg j))
      hH.le) _
  refine ⟨R,⟨i,mem_insert_self ..⟩,?_⟩
  intro f y hy hf hya
  by_contra! hn
  have hs : HasSum (fun j => if j ∈ R then w j else 0) (∑ j ∈ R, w j) := by
    have ht := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
      (s := R) (f := fun j => if j ∈ R then w j else 0)
      (fun _ hj => ite_eq_right hj)
    simpa using ht
  have hle (j : ι) :
      w j*f j + (if j ∈ R then w j else 0)*H ≤ w j*(H+a/2) := by
    split
    next hj =>
      rw [← mul_add,add_comm (f j)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hn j hj]) (hw.nonneg j)
    next =>
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (by linarith only [hf j,ha]) (hw.nonneg j)
  have hb := hasSum_le hle (hy.add (hs.mul_right H)) (hw.total.mul_right (H+a/2))
  linarith only [hb,hya,hR]

end Ternary.Critical.Observation
end
end
