import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common

noncomputable section
open scoped Classical
namespace ACG

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {X : Set V} {n d : ℕ} {f : W K V n}

private theorem rotate_sign (K : Type) [Field K] (hd : d ≤ n) :
    ((-1 : K) ^ (n-1)) ^ d = (-1 : K) ^ (d * (n-d)) := by
  by_cases hz : d = 0
  · simp [hz]
  rw [← pow_mul, Nat.mul_comm (n-1) d, show n-1 = n-d+(d-1) by omega, Nat.mul_add,
    pow_add, (Nat.even_mul_pred_self d).neg_one_pow, mul_one]

private theorem rotate_sign_cancel (d : ℕ) (x : K) :
    (-1 : K) ^ d * ((-1 : K) ^ d * x) = x := by
  rw [← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_mul]

theorem rotate_pow (hf : ∀ v : Fin n → V,
    f (v ∘ finRotate n) = (-1 : K) ^ (n-1) * f v) (v : Fin n → V) (hd : d ≤ n) :
    f (v ∘ (finRotate n ^ d : Equiv.Perm (Fin n))) = (-1 : K) ^ (d * (n-d)) * f v := by
  rw [← rotate_sign K hd]
  clear hd
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    rfl
  | succ d ih =>
    rw [pow_succ (finRotate n), pow_succ' ((-1 : K) ^ (n-1))]
    change f ((v ∘ (finRotate n ^ d : Equiv.Perm (Fin n))) ∘ finRotate n) = _
    rw [hf, ih, mul_assoc]

theorem word_apply (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]
    (n : ℕ) (v : Fin n → V) (f : W K V n) : word K V n v f = f v := rfl

theorem rotate_rel (K : Type) [Field K] [Module K V] (X : Set V) (v : Fin n → V) (hd : d ≤ n) :
    word K V n v - ((-1 : K) ^ (d * (n-d))) •
      word K V n (v ∘ (finRotate n ^ d : Equiv.Perm (Fin n))) ∈ rel K X n :=
  Submodule.subset_span (Or.inr ⟨v, d, hd, rfl⟩)

private theorem rotate_rel_one (K : Type) [Field K] [Module K V] (X : Set V) (v : Fin n → V) (hn : 1 ≤ n) :
    word K V n v - ((-1 : K) ^ (n-1)) • word K V n (v ∘ finRotate n) ∈ rel K X n := by
  simpa only [one_mul, pow_one] using rotate_rel K X v hn

-- Rotate once to turn the last-to-first pair into an interior pair.
theorem adjacent_rel (K : Type) [Field K] [Module K V] (hn : 2 ≤ n) (v : Fin n → V) (i : Fin n)
    (hi : v i ∈ X) (he : v i = v (finRotate n i)) : word K V n v ∈ rel K X n := by
  by_cases hlt : i.val + 1 < n
  · exact Submodule.subset_span (Or.inl ⟨v, i, hlt, hi, he, rfl⟩)
  let : NeZero n := ⟨by omega⟩
  have hne : i ≠ 0 := by
    intro h0
    rw [h0, Fin.val_zero] at hlt
    omega
  have hj : ((finRotate n).symm i).val + 1 < n := by
    rw [coe_finRotate_symm_of_ne_zero hne]
    omega
  have hr : word K V n (v ∘ finRotate n) ∈ rel K X n := by
    apply Submodule.subset_span
    left
    refine ⟨v ∘ finRotate n, (finRotate n).symm i, hj, ?_, ?_, rfl⟩
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
    · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using he
  have hh := (rel K X n).add_mem (rotate_rel_one K X v (by omega))
    ((rel K X n).smul_mem ((-1 : K) ^ (n-1)) hr)
  rwa [sub_add_cancel] at hh

theorem mem_T_iff :
    f ∈ T K X n ↔
      (∀ v : Fin n → V, f (v ∘ finRotate n) = (-1 : K) ^ (n-1) * f v) ∧
      (∀ (v : Fin n → V) (i : Fin n), v i ∈ X → v i = v (finRotate n i) → f v = 0) := by
  refine ⟨fun hf => ?_, fun h => Submodule.subset_span h⟩
  unfold T at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact hg
  | zero =>
    constructor
    · intro v
      rw [zero_apply, zero_apply, mul_zero]
    · intro v i _ _
      rfl
  | add g h _ _ hg hh =>
    constructor
    · intro v
      rw [add_apply, add_apply, hg.1 v, hh.1 v, mul_add]
    · intro v i hi he
      rw [add_apply, hg.2 v i hi he, hh.2 v i hi he, zero_add]
  | smul a g _ hg =>
    constructor
    · intro v
      rw [smul_apply, smul_apply, hg.1 v, smul_eq_mul,
        smul_eq_mul, mul_left_comm]
    · intro v i hi he
      rw [smul_apply, hg.2 v i hi he, smul_zero]

theorem T_le_dualCoannihilator (K : Type) [Field K] [Module K V] (X : Set V) (n : ℕ) :
    T K X n ≤ (rel K X n).dualCoannihilator := by
  intro f hf
  obtain ⟨hr, hx⟩ := mem_T_iff.mp hf
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  have hle : rel K X n ≤ LinearMap.ker (Module.Dual.eval K (W K V n) f) := by
    apply Submodule.span_le.mpr
    rintro _ (⟨v, i, _, hi, he, rfl⟩ | ⟨v, d, hd, rfl⟩)
    · exact hx v i hi he
    · rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, word_apply, word_apply, rotate_pow hr v hd,
        rotate_sign_cancel, sub_self]
  exact hle hφ

theorem T_eq_dualCoannihilator (K : Type) [Field K] [Module K V]
    (X : Set V) (n : ℕ) (hn : 2 ≤ n) :
    T K X n = (rel K X n).dualCoannihilator := by
  apply le_antisymm (T_le_dualCoannihilator K X n)
  intro f hf
  have hz := (Submodule.mem_dualCoannihilator f).mp hf
  refine mem_T_iff.mpr ⟨?_, ?_⟩
  · intro v
    have he := hz _ (rotate_rel_one K X v (by omega))
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, word_apply, word_apply,
      sub_eq_zero] at he
    rw [he, rotate_sign_cancel]
  · intro v i hi he
    exact hz _ (adjacent_rel K hn v i hi he)

variable [FiniteDimensional K V]

theorem rel_eq_dualAnnihilator (X : Set V) (n : ℕ) (hn : 2 ≤ n) :
    rel K X n = (T K X n).dualAnnihilator := by
  rw [T_eq_dualCoannihilator K X n hn, Subspace.dualCoannihilator_dualAnnihilator_eq]

-- Restriction identifies the quotient of the dual with the dual of cyclic tensors.
def cyclicDualEquiv (X : Set V) (n : ℕ) (hn : 2 ≤ n) :
    (Module.Dual K (W K V n) ⧸ rel K X n) ≃ₗ[K] Module.Dual K (T K X n) :=
  (Submodule.quotEquivOfEq _ _ (rel_eq_dualAnnihilator (K := K) X n hn)).trans
    (Subspace.quotAnnihilatorEquiv (T K X n))

theorem cyclicDualEquiv_word (X : Set V) (n : ℕ) (hn : 2 ≤ n) (v : Fin n → V)
    (f : T K X n) :
    cyclicDualEquiv X n hn (Submodule.Quotient.mk (word K V n v)) f = f.val v := by
  rw [cyclicDualEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    Subspace.quotAnnihilatorEquiv_apply, Submodule.dualRestrict_apply, word_apply]

theorem dual_eq (X : Set V) (n : ℕ) (hn : 2 ≤ n) :
    c K X n = Module.finrank K (T K X n) := by
  exact (cyclicDualEquiv (K := K) X n hn).finrank_eq.trans
    (Subspace.dual_finrank_eq (K := K) (V := ↥(T K X n)))

end ACG
