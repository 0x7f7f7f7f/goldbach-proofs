import Mathlib
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Spherical

/-! Split orthogonal principal series in a hyperbolic basis. -/

namespace LiuSplit

noncomputable section

abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev Mat (k : Type) (n : ℕ) := Matrix (Idx n) (Idx n) k

variable {n : ℕ}

abbrev e (i : Fin n) : Idx n := Sum.inl i
abbrev f (i : Fin n) : Idx n := Sum.inr i
def opp : Idx n → Idx n := Sum.elim f e
def pos : Idx n → ℕ := Sum.elim Fin.val (fun i => 2*n - 1 - i.val)

@[simp] lemma opp_e (i : Fin n) : opp (e i) = f i := rfl
@[simp] lemma opp_f (i : Fin n) : opp (f i) = e i := rfl
@[simp] lemma opp_opp (i : Idx n) : opp (opp i) = i := by cases i <;> rfl
@[simp] lemma opp_ne (i : Idx n) : opp i ≠ i := by cases i <;> simp [opp, e, f]
@[simp] lemma pos_e (i : Fin n) : pos (e i) = i.val := rfl
@[simp] lemma pos_f (i : Fin n) : pos (f i) = 2*n - 1 - i.val := rfl

lemma pos_lt (i : Idx n) : pos i < 2*n := by cases i <;> simp [pos] <;> omega
lemma pos_opp (i : Idx n) : pos (opp i) + pos i = 2*n - 1 := by
  cases i <;> simp only [pos, opp, Sum.elim_inl, Sum.elim_inr, e, f] <;> omega
lemma pos_inj : Function.Injective (pos (n := n)) := by
  intro i j h
  cases i <;> cases j <;> simp [pos] at h ⊢ <;> omega

def wt (x : Fin n → ℝ) : Idx n → ℝ := Sum.elim x (-x)

@[simp] lemma wt_e (x : Fin n → ℝ) (i : Fin n) : wt x (e i) = x i := rfl
@[simp] lemma wt_f (x : Fin n → ℝ) (i : Fin n) : wt x (f i) = -x i := rfl
@[simp] lemma wt_opp (x : Fin n → ℝ) (i : Idx n) : wt x (opp i) = -wt x i := by
  cases i <;> simp [wt, opp, e, f]

variable {k H : Type} [NontriviallyNormedField k] [Group H]

def Q (x : Idx n → k) := ∑ i, x (e i) * x (f i)

def model (g : H →* Mat k n) : Prop :=
  ∀ a : Mat k n, a ∈ Set.range g ↔ a.det = 1 ∧
    (∀ x : Idx n → k, Q (a.mulVec x) = Q x) ∧ ((2 : k) = 0 → Even (a - 1).rank)

def B (g : H →* Mat k n) (a : H) : Prop :=
  ∀ (i : Fin n) (j : Idx n), g a j (e i) ≠ 0 → ∃ l : Fin n, l ≤ i ∧ j = e l

def Bunit (g : H →* Mat k n) (a : H) : Prop :=
  B g a ∧ ∀ i, ‖g a (e i) (e i)‖ = 1

def Iw (g : H →* Mat k n) (a : H) : Prop :=
  (∀ i j, ‖g a i j‖ ≤ 1) ∧ ∀ i j, pos j < pos i → ‖g a i j‖ < 1

def chi (g : H →* Mat k n) (q : ℕ) (ord : k → ℤ) (α : Fin n → ℂ) (a : H) : ℂ :=
  ∏ i, (α i / (q : ℂ) ^ (n - 1 - i.val)) ^ ord (g a (e i) (e i))

def smooth (g : H →* Mat k n) (u : H → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ a : H, (∀ i j, ‖(g a - 1) i j‖ < ε) → ∀ h, u (h*a) = u h

def PS (g : H →* Mat k n) (q : ℕ) (ord : k → ℤ) (α : Fin n → ℂ) (u : H → ℂ) : Prop :=
  (∀ a : H, B g a → ∀ h, u (a*h) = chi g q ord α a * u h) ∧ smooth g u

def rt (a : H) (u : H → ℂ) : H → ℂ := fun h => u (h*a)

def Fixed (J : Subgroup H) (u : H → ℂ) : Prop := ∀ a ∈ J, rt a u = u

lemma rt_mul (a b : H) (u : H → ℂ) : rt (a*b) u = rt a (rt b u) := by
  funext h
  simp only [rt, mul_assoc]

@[simp] lemma rt_one (u : H → ℂ) : rt 1 u = u := by ext h; simp [rt]

lemma PS.unit {g : H →* Mat k n} {q : ℕ} {ord : k → ℤ} {π : k} {α : Fin n → ℂ}
    (s : LiuInert.Inert.Scale k q ord π) {u : H → ℂ} (hu : PS g q ord α u)
    {a : H} (ha : Bunit g a) (h : H) : u (a*h) = u h := by
  rw [hu.1 a ha.1]
  simp [chi, fun i => s.ord_norm (ha.2 i)]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure Presents (g : H →* Mat k n) (q : ℕ) (ord : k → ℤ) (α : Fin n → ℂ)
    (ρ : H →* Module.End ℂ V) (W : Submodule ℂ (H → ℂ)) (p : (H → ℂ) →ₗ[ℂ] V) : Prop where
  induced : ∀ u ∈ W, PS g q ord α u
  stable : ∀ u ∈ W, ∀ a : H, rt a u ∈ W ∧ p (rt a u) = ρ a (p u)
  onto : ∀ v : V, ∃ u ∈ W, p u = v

end

end LiuSplit
