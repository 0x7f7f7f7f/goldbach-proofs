import Conjectures.Goldbach.TwoListRestrictedSums.GridPowers

/-!
偶次范德蒙德幂与总和的混合系数。网格各行允许相差一项。
选取逐对平移使间距相等时行号必须递增，最后只留下唯一的最小总和。
-/

open Finset MvPolynomial TwoListRestrictedSumsWeightedSelection TwoListRestrictedSumsSeparatedRanks TwoListRestrictedSumsVandermondeStaircase TwoListRestrictedSumsGridPowers
noncomputable section
namespace TwoListRestrictedSumsEvenTotal

variable {n m r q : ℕ} {F : Type} [Field F]

def Good (F : Type) [Field F] (n m r q : ℕ) : Prop :=
  ∀ t : ℕ, 0 < t → t ≤ max (m*n) (n*r+q) → (t:F) ≠ 0

theorem good_zero (F : Type) [Field F] [CharZero F] (n m r q : ℕ) :
    Good F n m r q := fun _ ht _ => Nat.cast_ne_zero.mpr ht.ne'

def target (n m r q : ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i (width m r q i)

theorem at_row (i : Fin n) : target n m r q i = width m r q i := by
  simp [target,Finsupp.finsetSum_apply,Finsupp.single_apply]

theorem sum_bonus (hq : q ≤ n) : (∑ i : Fin n, bonus q i) = q := by
  have he : (range n).filter (fun i => i < q) = range q := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  unfold bonus
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < q then 1 else 0),← sum_filter,he]
  simp

theorem weight (hq : q ≤ n) :
    mass (target n m r q) = (↑(pairs n*(2*m):ℕ) : ℤ) + ↑(n*r+q:ℕ) := by
  rw [mass_eq,← Nat.cast_sum]
  simp only [at_row, width,sum_add_distrib, sum_const, card_univ, Fintype.card_fin,smul_eq_mul,
    sum_bonus hq]
  rw [← Nat.cast_add]
  congr 1
  linear_combination m * (twice n).symm

theorem width_le (i : Fin n) : width m r q i ≤ max (m*n) (n*r+q) := by
  have hn := i.isLt
  have he : m*(n-1)+m = m*n := by rw [← Nat.mul_succ,show (n-1).succ=n by omega]
  by_cases hh : r < m
  · apply le_trans _ (le_max_left _ _)
    unfold width bonus
    split <;> omega
  · have ha := Nat.mul_le_mul_right (n-1) (le_of_not_gt hh)
    have hb : r*(n-1)+r=n*r := by rw [← Nat.mul_succ,show (n-1).succ=n by omega,mul_comm]
    apply le_trans _ (le_max_right _ _)
    unfold width bonus
    split <;> omega

def link (F : Type) [Field F] (m : ℕ) (e : Pair n) : MvPolynomial (Fin n) F :=
  ∏ k ∈ range (2*m), (sep F e - C ((k:F)-m))

def trial (F : Type) [Field F] (n m r q : ℕ) : MvPolynomial (Fin n) F :=
  (∏ e ∈ edges n, link F m e) *
    ∏ k ∈ range (n*r+q), (total F n - C ((m*pairs n + (k+1):ℕ) : F))

theorem top (F : Type) [Field F] (m r : ℕ) (hq : q ≤ n) :
    Principal (ones n) (mass (target n m r q)) (trial F n m r q)
      (delta F n ^ (2*m) * total F n ^ (n*r+q)) := by
  rw [weight hq,trial]
  apply Principal.mul
  · apply complete
    intro e _
    simpa only [link,card_range] using linear (range (2*m)) (sep F e) (sep_top F e)
      (fun k => (k:F)-m)
  · simpa only [card_range] using linear (range (n*r+q)) (total F n) (total_top F n)
      (fun k => ((m*pairs n+(k+1):ℕ):F))

theorem trial_iff (y : Fin n → ℕ) :
    eval (fun i => (y i : F)) (trial F n m r q) ≠ 0 ↔
      (∀ i j : Fin n, i < j → ∀ k ∈ range (2*m),
        (y j:F)-y i-((k:F)-m) ≠ 0) ∧
      (∀ k ∈ range (n*r+q), ((∑ i, y i : ℕ):F) - ↑(m*pairs n+(k+1):ℕ) ≠ 0) := by
  simp only [trial,link,sep,total,map_mul,map_prod,map_sub,eval_X,eval_C,map_sum,
    mul_ne_zero_iff,prod_ne_zero_iff,Nat.cast_sum]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨fun i j hij => h ⟨i,j⟩ ((has_edge i j).mpr hij), g⟩
  · rintro ⟨h,g⟩
    exact ⟨fun ⟨i,j⟩ hij => h i j ((has_edge i j).mp hij),g⟩

theorem spacing {y : Fin n → ℕ}
    (h : ∀ i j : Fin n, i < j → ∀ k ∈ range (2*m),
      (y j:F)-y i-((k:F)-m) ≠ 0) : Apart m y := by
  intro i j hij
  by_contra! hn
  let k := y j+m-y i
  have hk : k ∈ range (2*m) := mem_range.mpr (by unfold k; omega)
  have he : (y j:F)+m=y i+(k:F) := by
    rw [← Nat.cast_add,← Nat.cast_add,show y j+m=y i+k by unfold k; omega]
  apply h i j hij k hk
  linear_combination he

theorem endpoint_only (y : Fin n → ℕ) (hy : ∀ i, y i ≤ width m r q i)
    (h : eval (fun i => (y i:F)) (trial F n m r q) ≠ 0) : ∀ i, y i = m*i.val := by
  obtain ⟨ha,hb⟩ := (trial_iff y).mp h
  have hp := spacing ha
  obtain ⟨hl,hu⟩ := limits hp hy
  apply endpoint hp
  by_contra he
  let k := (∑ i, y i) - m*pairs n - 1
  have hk : k ∈ range (n*r+q) := mem_range.mpr (by unfold k; omega)
  apply hb k hk
  rw [show (∑ i, y i) = m*pairs n+(k+1) by unfold k; omega,sub_self]

theorem endpoint_nonzero (hf : Good F n m r q) :
    eval (fun i : Fin n => ((m*i.val:ℕ):F)) (trial F n m r q) ≠ 0 := by
  apply (trial_iff (fun i : Fin n => m*i.val)).mpr
  constructor
  · intro i j hij k hk
    have h1 := Nat.mul_le_mul_left m (show i.val+1 ≤ j.val from hij)
    have h2 := Nat.mul_le_mul_left m (show j.val+1 ≤ n from j.isLt)
    rw [mul_add,mul_one] at h1 h2
    have h3 := mem_range.mp hk
    have hp := hf (m*j.val+m-(m*i.val+k)) (by omega) (le_trans (by omega) (le_max_left _ _))
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_add] at hp
    convert hp using 1
    ring
  · intro k hk
    have hp := hf (k+1) (by omega) (le_trans (mem_range.mp hk) (le_max_right _ _))
    rw [← mul_sum,← pairs,Nat.cast_add, sub_add_cancel_left]
    exact neg_ne_zero.mpr hp

def grid (F : Type) [Field F] (m r q : ℕ) (i : Fin n) : Finset F := by
  classical
  exact (range (width m r q i+1)).image Nat.cast

theorem card (hf : Good F n m r q) (i : Fin n) :
    (grid F m r q i).card = width m r q i+1 := by
  classical
  unfold grid
  rw [card_image_of_injOn,card_range]
  intro x hx y hy he
  have hw := width_le (m := m) (r := r) (q := q) i
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  rcases lt_trichotomy x y with h | h | h
  · have hn := hf (y-x) (by omega) (by omega)
    rw [Nat.cast_sub h.le,he,sub_self] at hn
    contradiction
  · exact h
  · have hn := hf (x-y) (by omega) (by omega)
    rw [Nat.cast_sub h.le,he,sub_self] at hn
    contradiction

/-- 每张表先给同一长度，另有 q 张可以各多用一项。 -/
theorem coefficient (hf : Good F n m r q) (hq : q ≤ n) :
    (delta F n ^ (2*m) * total F n ^ (n*r+q)).coeff (target n m r q) ≠ 0 := by
  classical
  let y : ∀ i : Fin n, grid F m r q i := fun i => ⟨((m*i.val:ℕ):F), by
    have ht := Nat.mul_le_mul_left m (show i.val ≤ n-1 by omega)
    exact mem_image.mpr ⟨m*i.val,mem_range.mpr (by unfold width; omega),rfl⟩⟩
  refine TwoListRestrictedSumsGridPowers.unique (top F m r hq) _ (fun i => by rw [card hf,at_row]) y
    (endpoint_nonzero hf) ?_
  intro x hx
  have h (i : Fin n) : ∃ k ∈ range (width m r q i + 1), (k:F) = x i :=
    mem_image.mp (x i).property
  choose z hz he using h
  have hv : (fun i => (x i:F)) = fun i => (z i:F) := funext fun i => (he i).symm
  rw [hv] at hx
  have hu := endpoint_only z (fun i => Nat.le_of_lt_succ (mem_range.mp (hz i))) hx
  funext i
  exact Subtype.ext ((he i).symm.trans (congrArg Nat.cast (hu i)))

end TwoListRestrictedSumsEvenTotal
