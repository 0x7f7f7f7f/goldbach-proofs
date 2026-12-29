import Mathlib
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames

/-! Partial flags supported by chosen hyperbolic pairs.  The same argument
works for the full odd space and for the even hyperplane in its middle. -/

noncomputable section
namespace TJ.Flag
open LiuInert LiuInert.Inert LiuInert.IW
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
  {g : G →* M k n} {H : Subgroup G}

structure Data (g : G →* M k n) (H : Subgroup G) (m : ℕ) where
  hg : model g
  tag : Fin m → J n
  inj : Function.Injective tag
  T : Submodule k (P k n)
  clean : Clean T
  dim : 2*m < Module.finrank k T
  left : ∀ i, std (e (tag i)) ∈ T
  right : ∀ i, std (f (tag i)) ∈ T
  stable : ∀ a ∈ H, ∀ x ∈ T, (g a).mulVec x ∈ T
  lift : ∀ a ∈ T, ∀ b ∈ T, Q a ≠ 0 → Q b ≠ 0 →
    ∃ h ∈ H, g h = reflM b * reflM a

namespace Data
variable (D : Data g H m)

def rows (j : ℕ) : Set (I n) := {t | ∃ i : Fin m, i.val < j ∧ t = e (D.tag i)}
def cols (j : ℕ) : Set (I n) := {t | ∃ i : Fin m, i.val < j ∧ t = f (D.tag i)}
def E (i : Fin m) : P k n := std (e (D.tag i))
def F (i : Fin m) : P k n := std (f (D.tag i))
def old (i : Fin m) := D.E '' {j | j < i}

theorem e_rows (i : Fin m) (l : ℕ) : e (D.tag i) ∈ D.rows l ↔ i.val < l := by
  constructor
  · rintro ⟨j,hj,h⟩
    rwa [D.inj (Sum.inl.inj h)]
  exact fun h => ⟨i,h,rfl⟩

theorem f_cols (i : Fin m) (l : ℕ) : f (D.tag i) ∈ D.cols l ↔ i.val < l := by
  constructor
  · rintro ⟨j,hj,h⟩
    rwa [D.inj (Sum.inl.inj (Sum.inr.inj h))]
  exact fun h => ⟨i,h,rfl⟩

theorem f_out (i : J n) (l : ℕ) : f i ∉ D.rows l := by
  rintro ⟨j,_,h⟩
  cases h

theorem e_out (i : J n) (l : ℕ) : e i ∉ D.cols l := by
  rintro ⟨j,_,h⟩
  cases h

theorem rows_mono {l r : ℕ} (h : l ≤ r) : D.rows l ⊆ D.rows r := by
  rintro x ⟨i,hi,rfl⟩
  exact ⟨i,hi.trans_le h,rfl⟩

theorem eq_zero (i : Fin m) : Q (D.E i) = 0 := by
  rw [E,Qstd,ite_eq_right (by intro h;cases h)]

theorem old_iff (i : Fin m) (x : P k n) :
    Perp x (D.old i) ↔ ∀ j < i, x (f (D.tag j)) = 0 := by
  constructor
  · intro h j hj
    rw [← epol x (D.tag j),pol_swap]
    exact h _ ⟨j,hj,rfl⟩
  rintro h _ ⟨j,hj,rfl⟩
  rw [pol_swap]
  exact (epol x (D.tag j)).trans (h _ hj)

theorem E_old (i : Fin m) : Perp (D.E i) (D.old i) := by
  rw [old_iff]
  intro j _
  simp [E,std_ap,e,f]

theorem F_old (i : Fin m) : Perp (D.F i) (D.old i) := by
  rw [old_iff]
  intro j hj
  have h : f (D.tag j) ≠ f (D.tag i) := fun h =>
    hj.ne (D.inj (Sum.inl.inj (Sum.inr.inj h)))
  exact (std_ap _ _).trans (ite_eq_right h)

open scoped Classical

def part (s : Set (I n)) (x : P k n) : P k n := s.indicator x

theorem part_mem (s : Set (I n)) (x : P k n)
    (h : ∀ t ∈ s, std t ∈ D.T) : part s x ∈ D.T := by
  rw [← expand_std (part s x)]
  apply D.T.sum_mem
  intro t _
  by_cases ht : t ∈ s
  · exact D.T.smul_mem _ (h _ ht)
  simp only [part,Set.indicator_of_notMem ht,zero_smul,D.T.zero_mem]

theorem er_mem (i : Fin m) (x : P k n) : part (D.rows i.val) x ∈ D.T := by
  apply D.part_mem
  rintro t ⟨j,_,rfl⟩
  exact D.left _

theorem fc_mem (i : Fin m) (x : P k n) : part (D.cols i.val) x ∈ D.T := by
  apply D.part_mem
  rintro t ⟨j,_,rfl⟩
  exact D.right _

theorem erQ (i : Fin m) (x : P k n) : Q (part (D.rows i.val) x) = 0 := by
  have hz : z ∉ D.rows i.val := by rintro ⟨j,_,h⟩; cases h
  simp [Q,part,D.f_out,hz]

theorem erpol (i : Fin m) (x y : P k n) (hy : Perp y (D.old i)) :
    pol (part (D.rows i.val) x) y = 0 := by
  rw [← expand_std (part (D.rows i.val) x), pol_eq,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [← pol_eq,pol_smul]
  by_cases ht : t ∈ D.rows i.val
  · obtain ⟨j,hj,rfl⟩ := ht
    rw [pol_swap,show pol y (std (e (D.tag j))) = 0 from hy _ ⟨j,hj,rfl⟩,mul_zero]
  rw [part,Set.indicator_of_notMem ht,zero_mul]

theorem fcpol (i : Fin m) (x y : P k n) (hy : ∀ j < i, y (e (D.tag j)) = 0) :
    pol (part (D.cols i.val) x) y = 0 := by
  rw [← expand_std (part (D.cols i.val) x), pol_eq,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [← pol_eq,pol_smul]
  by_cases ht : t ∈ D.cols i.val
  · obtain ⟨j,hj,rfl⟩ := ht
    rw [show pol (std (f (D.tag j))) y = 0 from (fpol y _).trans (hy _ hj),mul_zero]
  rw [part,Set.indicator_of_notMem ht,zero_mul]

end Data
end TJ.Flag
