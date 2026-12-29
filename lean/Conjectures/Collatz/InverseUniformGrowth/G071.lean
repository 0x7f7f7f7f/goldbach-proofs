import Conjectures.Collatz.InverseUniformGrowth.G069
section
 



noncomputable section

namespace Ternary.Critical.Observation

open Ternary.Sync Filter Finset

variable {ι : Type*} {w : ι → ℝ} {c : ι → ℤ} {h : ℕ} {u : ℤ}
variable {a H L σ E : ℝ} {m l : ℕ}

theorem select_gain (hw : Probability w) (ha : 0 < a) (hH : 0 < H) :
    ∃ S : Finset ι, S.Nonempty ∧ ∀ (f : ι → ℝ) (y L E : ℝ),
      0 < L → E ≤ L*(a/2) → HasSum (fun i => w i*f i) y → (∀ i, f i ≤ L*(2*H)) → L*a-E ≤ y →
      ∃ i ∈ S, L*(a/2)-E ≤ f i := by
  classical
  obtain ⟨S,hs⟩ := finite_mass (H := 2*H) hw ha
  obtain ⟨i,_⟩ := some_atom hw
  let R := insert i S
  have hR : 2*H < (∑ j ∈ R, w j)*(2*H)+a/2 := by
    apply lt_of_lt_of_le hs
    exact add_le_add_left (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (subset_insert i S) (fun j _ _ => hw.nonneg j))
      (by positivity)) _
  refine ⟨R,⟨i,mem_insert_self ..⟩,?_⟩
  intro f y L E hpos he hy hf hya
  by_contra! hn
  have hs' : HasSum (fun j => if j ∈ R then w j else 0) (∑ j ∈ R, w j) := by
    have ht := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
      (s := R) (f := fun j => if j ∈ R then w j else 0) (fun _ hj => ite_eq_right hj)
    simpa using ht
  have hle (j : ι) :
      w j*f j + (if j ∈ R then w j else 0)*(L*(2*H)) ≤
        w j*(L*(2*H)+(L*(a/2)-E)) := by
    split
    next hj =>
      rw [← mul_add,add_comm (f j)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hn j hj]) (hw.nonneg j)
    next =>
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (by linarith only [hf j,he]) (hw.nonneg j)
  have hb := hasSum_le hle (hy.add (hs'.mul_right _)) (hw.total.mul_right _)
  linarith only [hb,hya,mul_lt_mul_of_pos_left hR hpos]

theorem gain_sum (hw : Probability w) (c : ι → ℤ) (m l : ℕ) (x : ℤ) (L σ : ℝ) :
    HasSum (fun i => w i * (L*readW m (x+c i) -
      σ*(readW (m+l) (x+c i) - readW m (x+c i))))
      (L*average w c m x - σ*(average w c (m+l) x - average w c m x)) := by
  have h₁ := average_sum hw c m x
  have h₂ := average_sum hw c (m+l) x
  convert (h₁.mul_left L).sub ((h₂.sub h₁).mul_left σ) using 1
  funext i
  ring

theorem signed_le {r s : ℝ} (hs : σ=1 ∨ σ = -1) (hr : |r| ≤ s) :
    σ*r ≤ s ∧ -(σ*r) ≤ s := by
  rcases hs with rfl|rfl <;> obtain ⟨h₁,h₂⟩ := abs_le.mp hr <;>
    constructor <;> linarith only [h₁,h₂]

theorem route_gain (hw : Probability w) (hh : 1 ≤ h)
    (hc : ∀ i, ¬3 ∣ u+c i) (ha : 0 < a) (hH : 0 < H)
    (hbox : ∀ n, Between a H (W n)) :
    ∃ d R : ℕ, ∀ (m l : ℕ) (L E : ℝ), 0 < L → E ≤ L*(a/2) →
      (∀ y, |W (m+l) y - W m y| ≤ L*W m y) →
      (∀ x : ℤ, x ≡ u [ZMOD (3:ℤ)^h] →
        |average w c (m+l) x - average w c m x| ≤ E) →
      ∀ (t : Target) (σ : ℝ), σ = 1 ∨ σ = -1 →
        ∃ (k : ℕ) (y : Target), k ≤ R ∧ IntegerTree.T^[k] y.val = t.val ∧
          IntegerTree.odds k y.val = d ∧
          L*(a/2)-E ≤ L*W m y - σ*(W (m+l) y-W m y) := by
  obtain ⟨S,hS,hsel⟩ := select_gain hw ha hH
  obtain ⟨d,R,hroute⟩ := route hh hc S hS
  refine ⟨d,R,?_⟩
  intro m l L E hL he hb ho t σ hs
  obtain ⟨x,k,hk,hx,hpaths⟩ := hroute t
  have h1 (i : ι) :
      L*readW m (x+c i) - σ*(readW (m+l) (x+c i)-readW m (x+c i)) ≤ L*(2*H) := by
    have hu := unit_add hh (hc i) hx
    rw [readW_eq _ hu,readW_eq _ hu]
    let y : Target := ⟨x+c i,hu⟩
    linarith only [(signed_le hs (hb y)).2,mul_le_mul_of_nonneg_left (hbox m y).2 hL.le]
  have h2 : a ≤ average w c m x := by
    have hv (i : ι) : a ≤ readW m (x+c i) := by
      rw [readW_eq _ (unit_add hh (hc i) hx)]
      exact (hbox m _).1
    simpa only [one_mul] using hasSum_le
      (fun i => mul_le_mul_of_nonneg_left (hv i) (hw.nonneg i))
      (hw.total.mul_right a) (average_sum hw c m x)
  have h3 := sub_le_sub (mul_le_mul_of_nonneg_left h2 hL.le) (signed_le hs (ho x hx)).1
  obtain ⟨i,hi,hgain⟩ := hsel _ _ L E hL he (gain_sum hw c m l x L σ) h1 h3
  have hu := unit_add hh (hc i) hx
  rw [readW_eq _ hu,readW_eq _ hu] at hgain
  exact ⟨k,⟨x+c i,hu⟩,hk,(hpaths i hi).1,(hpaths i hi).2,hgain⟩

end Ternary.Critical.Observation
end
end
