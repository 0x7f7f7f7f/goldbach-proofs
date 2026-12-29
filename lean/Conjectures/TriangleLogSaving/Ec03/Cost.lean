import Conjectures.TriangleLogSaving.Ec03.RingPack
import Mathlib.Algebra.BigOperators.Fin

/-!
On the unit-weight subgraph the alternating sum cancels every
endpoint function and leaves exactly four.
-/
open Finset Real Filter
noncomputable section
namespace EC03

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

def unitEdges (n : ℕ) : Finset Edge := (open scoped Classical in
  (edges n).filter fun e => |wt n e.1.1| = 1 ∧ |wt n e.1.2| = 1)

def err (n : ℕ) (u v : ℕ → ℝ) (e : Edge) : ℝ :=
  wt n e.1.1 * wt n e.1.2 - u e.2.1 - v e.2.2

def cost (n : ℕ) (u v : ℕ → ℝ) (e : Edge) : ℝ :=
  log e.2.1 * log e.2.2 * |err n u v e|

variable {n : ℕ} {r : Ring4}

private theorem log_large {p : ℕ} (hn : 0 < n) (hl : 1 ≤ log n) (hp : n < p^2) :
    (1 + log n) / 4 ≤ log p := by
  have h := log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hp.le)
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h
  linarith

theorem mass_large {e : Edge} (hn : 0 < n) (hl : 1 ≤ log n) (he : e ∈ edges n) :
    (1 + log n)^2 / 16 ≤ log e.2.1 * log e.2.2 := by
  obtain ⟨_,_,_,_,_,hp,hq,_⟩ := mem_filter.mp he
  have a := log_large hn hl hp
  have b := log_large hn hl hq
  exact (show (1 + log n)^2 / 16 = (1 + log n) / 4 * ((1 + log n) / 4) by
    ring).trans_le (mul_le_mul a b (by linarith) (by linarith))

theorem alternation (hr : ok n r) (u v : ℕ → ℝ) :
    err n u v (r 0) - err n u v (r 1) - err n u v (r 2) + err n u v (r 3) = 4 := by
  obtain ⟨_,p₀,p₂,_,q₀,q₁,_,_,a₀,a₁,a₂,a₃,b₀,b₂,b₁,b₃⟩ := hr
  simp only [err,a₀,a₁,a₂,a₃,b₀,b₂,b₁,b₃,p₀,p₂,q₀,q₁]
  ring

theorem ring_cost (hn : 0 < n) (hl : 1 ≤ log n) (hr : ok n r) (u v : ℕ → ℝ) :
    (1 + log n)^2 / 16 ≤ ∑ i : Fin 4, cost n u v (r i) := by
  have h : 1 ≤ ∑ i : Fin 4, |err n u v (r i)| := by
    rw [Fin.sum_univ_four]
    linarith only [alternation hr u v, le_abs_self (err n u v (r 0)),
      neg_le_abs (err n u v (r 1)),neg_le_abs (err n u v (r 2)),
      le_abs_self (err n u v (r 3))]
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ (1 + log n)^2 / 16) h).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (mass_large hn hl (hr.1 i)) (abs_nonneg _)

theorem ring_unit (hr : ok n r) (i : Fin 4) : r i ∈ unitEdges n := by
  refine mem_filter.mpr ⟨hr.1 i, ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,a₀,a₁,a₂,a₃,b₀,b₂,b₁,b₃⟩ := hr
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · norm_num [a₀, b₀]
  · norm_num [a₁, b₁]
  · norm_num [a₂, b₂]
  · norm_num [a₃, b₃]

private theorem ring_inj (hr : ok n r) : Function.Injective r := by
  obtain ⟨_,ha,hb,hp,hc,hd,hq,_⟩ := hr
  intro i j hij
  have h₁ := congrArg (fun e : Edge => e.2.1) hij
  have h₂ := congrArg (fun e : Edge => e.2.2) hij
  change (r i).2.1 = (r j).2.1 at h₁
  change (r i).2.2 = (r j).2.2 at h₂
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    first | rfl | (exfalso; omega)

theorem cost_lower (hn : 0 < n) (hl : 1 ≤ log n) (R : Finset Ring4)
    (hd : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ i j, r i ≠ s j)
    (hr : ∀ r ∈ R, ok n r) (u v : ℕ → ℝ) :
    (R.card:ℝ) * (1 + log n)^2 / 16 ≤ ∑ e ∈ unitEdges n, cost n u v e := by
  classical
  let f (x : Ring4 × Fin 4) := x.1 x.2
  let S := R ×ˢ (univ : Finset (Fin 4))
  have hi : Set.InjOn f S := by
    rintro ⟨r,i⟩ hri ⟨s,j⟩ hsj h
    have h₁ : r ∈ R := (mem_product.mp hri).1
    have h₂ : s ∈ R := (mem_product.mp hsj).1
    have he : r = s := Classical.byContradiction fun hne => hd r h₁ s h₂ hne i j h
    subst s
    exact Prod.ext rfl (ring_inj (hr r h₁) h)
  have hs : S.image f ⊆ unitEdges n := by
    intro e he
    obtain ⟨⟨r,i⟩,hri,rfl⟩ := mem_image.mp he
    exact ring_unit (hr r (mem_product.mp hri).1) i
  calc
    _ = ∑ _ ∈ R, (1 + log n)^2 / 16 := by rw [sum_const,nsmul_eq_mul,mul_div_assoc]
    _ ≤ ∑ r ∈ R, ∑ i : Fin 4, cost n u v (r i) :=
      sum_le_sum fun r h => ring_cost hn hl (hr r h) u v
    _ = ∑ x ∈ S, cost n u v (f x) := (sum_product R univ (fun x => cost n u v (f x))).symm
    _ ≤ _ := sum_le_sum_of_injOn f hi hs (fun _ _ => le_rfl) (by
      intro e he _
      exact mul_nonneg ((by positivity : 0 ≤ (1 + log n)^2 / 16).trans
        (mass_large hn hl (mem_filter.mp he).1)) (abs_nonneg _))

end EC03
