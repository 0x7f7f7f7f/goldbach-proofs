import Conjectures.Goldbach.TwoListRestrictedSums.VandermondeStaircase
import Conjectures.Goldbach.TwoListRestrictedSums.SeparatedRanks

/-!
用单个非零列表点评估最高层，另给成对差和总和的乘积接口。
-/

open Finset MvPolynomial TwoListRestrictedSumsWeightedSelection TwoListRestrictedSumsSeparatedRanks TwoListRestrictedSumsVandermondeStaircase
noncomputable section
namespace TwoListRestrictedSumsGridPowers

variable {n : ℕ} {F : Type} [Field F]

abbrev Pair (n : ℕ) := Σ _ : Fin n, Fin n

def edges (n : ℕ) : Finset (Pair n) := univ.sigma fun i => Ioi i

theorem has_edge (i j : Fin n) : (⟨i,j⟩ : Pair n) ∈ edges n ↔ i < j := by
  simp [edges]

theorem size (n : ℕ) : (edges n).card = pairs n := by
  rw [edges,card_sigma,pairs,← Equiv.sum_comp Fin.revPerm (fun i : Fin n => i.val)]
  apply sum_congr rfl
  intro i _
  rw [Fin.card_Ioi,Fin.revPerm_apply,Fin.val_rev]
  omega

def ones (n : ℕ) (_ : Fin n) : ℤ := 1

def mass (a : Fin n →₀ ℕ) : ℤ := Finsupp.weight (ones n) a

theorem mass_eq (a : Fin n →₀ ℕ) : mass a = ∑ i, (a i:ℤ) := by
  rw [mass,Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  simp only [ones,nsmul_eq_mul,mul_one]

def sep (F : Type) [Field F] (e : Pair n) : MvPolynomial (Fin n) F := X e.2 - X e.1

def total (F : Type) [Field F] (n : ℕ) : MvPolynomial (Fin n) F := ∑ i, X i

theorem sep_top (F : Type) [Field F] (e : Pair n) :
    Principal (ones n) 1 (sep F e) (sep F e) := by
  rw [sep,sub_eq_add_neg]
  exact (Principal.var (ones n) e.2).add (Principal.var _ e.1).neg

theorem total_top (F : Type) [Field F] (n : ℕ) :
    Principal (ones n) 1 (total F n) (total F n) :=
  Principal.sum _ _ _ (fun i _ => Principal.var _ i)

theorem delta_prod (F : Type) [Field F] (n : ℕ) :
    (∏ e ∈ edges n, sep F e) = delta F n := by
  rw [edges,prod_sigma,delta,Matrix.det_vandermonde]
  rfl

theorem translated {p q : MvPolynomial (Fin n) F} (h : Principal (ones n) 1 p q)
    (c : F) : Principal (ones n) 1 (p-C c) q := by
  rw [sub_eq_add_neg]
  have g := ((Principal.const (ones n) c).lower (show (0:ℤ)<1 by decide)).neg
  simpa only [neg_zero,add_zero] using h.add g

theorem factors {I : Type} (s : Finset I)
    (p q : I → MvPolynomial (Fin n) F) (k : ℕ)
    (h : ∀ i ∈ s, Principal (ones n) k (p i) (q i)) :
    Principal (ones n) (↑(s.card*k:ℕ)) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_mul] using
    Principal.prod s (fun _ => (k:ℤ)) p q h

theorem linear {I : Type} (s : Finset I) (f : MvPolynomial (Fin n) F)
    (h : Principal (ones n) 1 f f) (c : I → F) :
    Principal (ones n) s.card (∏ i ∈ s, (f-C (c i))) (f^s.card) := by
  simpa only [prod_const,mul_one] using
    factors s (fun i => f-C (c i)) (fun _ => f) 1 (fun i _ => translated h (c i))

theorem complete (d : ℕ) (P : Pair n → MvPolynomial (Fin n) F)
    (h : ∀ e ∈ edges n, Principal (ones n) d (P e) (sep F e ^ d)) :
    Principal (ones n) (↑(pairs n*d:ℕ)) (∏ e ∈ edges n, P e) (delta F n ^ d) := by
  rw [← size,← delta_prod,← prod_pow]
  exact factors _ _ _ d h

theorem degree_test (p : MvPolynomial (Fin n) F) (D : Fin n →₀ ℕ)
    (hd : ∀ a, mass D < mass a → p.coeff a = 0) :
    ∀ a ∈ p.support, a ≠ D → ∃ i, a i < D i := by
  intro a ha hne
  by_contra! h
  have ht : ∃ i, D i < a i := by
    by_contra! hh
    exact hne (Finsupp.ext fun i => le_antisymm (hh i) (h i))
  apply mem_support_iff.mp ha (hd _ ?_)
  rw [mass_eq,mass_eq]
  obtain ⟨i,hi⟩ := ht
  exact sum_lt_sum (fun j _ => by exact_mod_cast h j)
    ⟨i,mem_univ i,by exact_mod_cast hi⟩

theorem weight_ne {A : Finset F} {N : ℕ} (h : A.card=N+1) (t : A) :
    TwoListRestrictedSumsPairMoment.lagWeight A N t ≠ 0 := by
  classical
  have hi : Set.InjOn (id : F → F) A := fun _ _ _ _ he => he
  have hh := Polynomial.leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero hi t.property)
  rw [Polynomial.leadingCoeff,Lagrange.natDegree_basis hi t.property,h,Nat.add_sub_cancel] at hh
  exact hh

/-- 各坐标恰用次数加一项，整个网格上恰剩下一个非零点。 -/
theorem unique {p q : MvPolynomial (Fin n) F} {D : Fin n →₀ ℕ}
    (h : Principal (ones n) (mass D) p q)
    (S : Fin n → Finset F) (hs : ∀ i, (S i).card = D i + 1)
    (y : ∀ i, S i) (hy : eval (fun i => (y i:F)) p ≠ 0)
    (hu : ∀ x : ∀ i, S i, eval (fun i => (x i:F)) p ≠ 0 → x = y) :
    q.coeff D ≠ 0 := by
  classical
  rw [← h.same D rfl,← grid_read p D (degree_test _ _ h.left) S (fun i => (hs i).symm ▸
    Nat.lt_succ_self _),sum_eq_single_of_mem y (mem_univ _)]
  · exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => weight_ne (hs i) _) hy
  · intro x _ hne
    rw [not_not.mp (mt (hu x) hne),mul_zero]

end TwoListRestrictedSumsGridPowers
