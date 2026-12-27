import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.TangentExponential
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A]

def layer (h : A) (m : ℕ) :=
  Submodule.span ℂ {x : A | ∃ k : ℕ, m ≤ k ∧ h*x-x*h = (k : ℂ) • x}

theorem layerMono (h : A) {m n : ℕ} (hm : m ≤ n) : layer h n ≤ layer h m := by
  apply Submodule.span_le.mpr
  rintro x ⟨k,hk,hx⟩
  exact Submodule.subset_span ⟨k,le_trans hm hk,hx⟩

theorem layerMul (h : A) {i j : ℕ} {a b : A} (ha : a ∈ layer h i) (hb : b ∈ layer h j) :
    a*b ∈ layer h (i+j) := by
  unfold layer at ha hb
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨k,hk,hx⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
    | mem y hy =>
      obtain ⟨l,hl,hy⟩ := hy
      refine Submodule.subset_span ⟨k+l,Nat.add_le_add hk hl,?_⟩
      rw [Nat.cast_add,add_smul,← smul_mul_assoc,← hx,← mul_smul_comm,← hy]
      noncomm_ring

theorem layerPowers (h x : A) (m : ℕ) (hx : h*x-x*h = (m : ℂ) • x) (k : ℕ) :
    x^k ∈ layer h (k*m) := by
  induction k with
  | zero =>
    simp only [pow_zero,zero_mul]
    exact Submodule.subset_span ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact layerMul h ih (Submodule.subset_span ⟨m,le_rfl,hx⟩)

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem layerTaylor (h x : Module.End ℂ V) (m : ℕ) (hx : h*x-x*h = (m : ℂ) • x)
    (n : ℕ) (hn : 2 ≤ n) (t : ℂ) :
    truncated n x t - (1 + t • x) ∈ layer h (2*m) := by
  induction n, hn using Nat.le_induction with
  | base => simp [truncated,Finset.sum_range_succ]
  | succ n hn ih =>
    unfold truncated at *
    rw [Finset.sum_range_succ,add_sub_right_comm]
    exact Submodule.add_mem _ ih (Submodule.smul_mem _ _
      (layerMono h (Nat.mul_le_mul_right m hn) (layerPowers h x m hx n)))

end
end ResearchSupport.Defs.Ramanujan.Integration
