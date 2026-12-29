import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinValue
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Selection

/-! The middle three-dimensional quotient of the flag. -/

namespace TJ.Spin

open LiuInert LiuInert.Inert

variable {k G : Type} {n : ℕ}

def idx (hn : 2 ≤ n) : Fin 3 → I n := ![e (hi hn), f (hi hn), Inert.z]

def block (hn : 2 ≤ n) (A : M k n) : M3 k := A.submatrix (idx hn) (idx hn)

theorem idx_injective (hn : 2 ≤ n) : Function.Injective (idx hn) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [idx, e, f, Inert.z] at h ⊢

theorem idx_range (hn : 2 ≤ n) (i : I n) :
    i ∈ Set.range (idx hn) ↔ i = e (hi hn) ∨ i = f (hi hn) ∨ i = Inert.z := by
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [idx]
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem idx_level (hn : 2 ≤ n) (i : Fin 3) : level n (idx hn i) = n := by
  fin_cases i
  · exact level_hi hn
  · change level n (bar (e (hi hn))) = n
    rw [level_bar, level_hi]
    omega
  · rfl

theorem below_level (hn : 2 ≤ n) {i : J n} (h : i ≠ hi hn) : level n (e i) < n := by
  change blockN i < n
  have hh : i.val ≠ 2*n-1 := fun heq => h (Fin.ext heq)
  unfold blockN
  split <;> omega

theorem above_level (hn : 2 ≤ n) {i : J n} (h : i ≠ hi hn) : n < level n (f i) := by
  change n < level n (bar (e i))
  rw [level_bar]
  have := below_level hn h
  omega

theorem level_range (hn : 2 ≤ n) (i : I n) :
    level n i = n ↔ i ∈ Set.range (idx hn) := by
  constructor
  · intro h
    rcases i with i | i | ⟨⟩
    · by_cases hi' : i = hi hn
      · subst i; exact ⟨0, rfl⟩
      · exact ((below_level hn hi').ne h).elim
    · by_cases hi' : i = hi hn
      · subst i; exact ⟨1, rfl⟩
      · exact ((above_level hn hi').ne' h).elim
    · exact ⟨2, rfl⟩
  · rintro ⟨j, rfl⟩
    exact idx_level hn j

section Matrices
variable [Field k]

def pad (hn : 2 ≤ n) (x : Vec k) : P k n :=
  Sum.elim (fun i => if i = hi hn then x 0 else 0)
    (Sum.elim (fun i => if i = hi hn then x 1 else 0) (fun _ => x 2))

theorem pad_idx (hn : 2 ≤ n) (x : Vec k) (j : Fin 3) : pad hn x (idx hn j) = x j := by
  fin_cases j <;> simp [pad, idx, e, f, Inert.z]

theorem pad_zero (hn : 2 ≤ n) (x : Vec k) (i : I n) (h : i ∉ Set.range (idx hn)) :
    pad hn x i = 0 := by
  rw [idx_range] at h
  rcases i with i | i | ⟨⟩ <;> simp [pad, e, f, Inert.z] at h ⊢ <;> exact fun hi' => (h hi').elim

theorem block_one (hn : 2 ≤ n) : block hn (1 : M k n) = 1 :=
  Matrix.submatrix_one _ (idx_injective hn)

theorem block_mulVec (hn : 2 ≤ n) (A : M k n) (x : P k n)
    (hs : ∀ i, i ∉ Set.range (idx hn) → x i = 0) :
    (block hn A).mulVec (x ∘ idx hn) = (A.mulVec x) ∘ idx hn := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  refine Fintype.sum_of_injective _ (idx_injective hn) _ _ ?_ (fun _ => rfl)
  intro j hj
  rw [hs j hj, mul_zero]

theorem block_pad (hn : 2 ≤ n) (A : M k n) (x : Vec k) :
    (block hn A).mulVec x = (A.mulVec (pad hn x)) ∘ idx hn := by
  have h := block_mulVec hn A (pad hn x) (pad_zero hn x)
  rwa [show pad hn x ∘ idx hn = x from funext (pad_idx hn x)] at h

theorem Q_block (hn : 2 ≤ n) (x : P k n) (hx : ∀ i, i ≠ hi hn → x (f i) = 0) :
    Q 1 (x ∘ idx hn) = Inert.Q x := by
  rw [Inert.Q, Finset.sum_eq_single (hi hn)]
  · rw [Q, one_mul]
    rfl
  · exact fun j _ hj => by rw [hx j hj, mul_zero]
  · simp

theorem pad_Q (hn : 2 ≤ n) (x : Vec k) : Inert.Q (pad hn x) = Q 1 x := by
  have h : ∀ i, i ≠ hi hn → pad hn x (f i) = 0 := fun _ hi' => ite_eq_right hi'
  rw [← Q_block hn _ h, show pad hn x ∘ idx hn = x from funext (pad_idx hn x)]

end Matrices

variable [NontriviallyNormedField k] [Group G] {g : G →* M k n} {a b : G}

theorem block_mul (hn : 2 ≤ n) (ha : Par g a) (hb : Par g b) :
    block hn (g (a*b)) = block hn (g a) * block hn (g b) := by
  ext i j
  rw [map_mul, block, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective _ (idx_injective hn) _ _ ?_ (fun _ => rfl)
  intro l hl
  rw [← level_range] at hl
  rcases lt_or_gt_of_ne hl with h | h
  · rw [ha (h.trans_eq (idx_level hn i).symm), zero_mul]
  · rw [hb ((idx_level hn j).trans_lt h), mul_zero]

theorem block_Q (hn : 2 ≤ n) (hg : model g) (ha : Par g a) (x : Vec k) :
    Q 1 ((block hn (g a)).mulVec x) = Q 1 x := by
  rw [block_pad, Q_block, mq hg, pad_Q]
  intro i hi'
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ Set.range (idx hn)
  · have h := (level_range hn j).mpr hj
    rw [ha (h.trans_lt (above_level hn hi')), zero_mul]
  · rw [pad_zero hn x j hj, mul_zero]

end TJ.Spin
