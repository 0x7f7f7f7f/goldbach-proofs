import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylParts
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylProjection

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
Only the projection onto the trivial summand contributes to the weighted trace.
This proof uses cyclicity for two root operators and a shift of the weight index.
-/

open Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ : ι → L} {X : L → Matrix ι ι K} {T : Matrix ι ι K}

def trW (μ : ι → L) (d : L → ℤ) (M : Matrix ι ι K) : K :=
  ∑ i, (d (μ i) : K) * M i i

omit [DecidableEq ι] in
theorem trW_add (μ : ι → L) (d : L → ℤ) (M N : Matrix ι ι K) :
    trW μ d (M+N) = trW μ d M + trW μ d N := by
  simp only [trW, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem trW_sub (μ : ι → L) (d : L → ℤ) (M N : Matrix ι ι K) :
    trW μ d (M-N) = trW μ d M - trW μ d N := by
  simp only [trW, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq ι] in
theorem trW_sum (μ : ι → L) (d : L → ℤ) {J : Type} (s : Finset J) (F : J → Matrix ι ι K) :
    trW μ d (∑ j ∈ s, F j) = ∑ j ∈ s, trW μ d (F j) := by
  simp only [trW, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem trW_diag (μ : ι → L) (s : Finset L) (T : Matrix ι ι K) :
    trW μ (coeff s) (diagSq K μ * T) =
      ∑ a ∈ s, trW μ (slope s a) (cartMat K μ a * T) := by
  unfold trW
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagSq, diagonal_mul, ← mul_assoc, mul_comm (coeff s (μ i) : K),
    coeff_parts_cast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cartMat, diagonal_mul]
  ring

theorem RootRep.trW_swap (hr : RootRep μ X) {a : L} (ha : Rt a)
    {s : Finset L} (hs : a ∈ s) (M : Matrix ι ι K) :
    trW μ (slope s a) (M * X a) - trW μ (coeff s) (M * X a) =
      trW μ (slope s a) (X a * M) + trW μ (coeff s) (X a * M) := by
  unfold trW
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [← sub_mul, ← add_mul]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hn : X a j i = 0
  · rw [hn, mul_zero, zero_mul, mul_zero, mul_zero]
  rw [hr.shift a ha j i hn, coeff_shift_cast K hs, mul_comm (M i j)]

theorem RootRep.trW_pair (hr : RootRep μ X) (hT : Central X T) {a : L} (ha : Rt a)
    {s : Finset L} (hs : a ∈ s) :
    trW μ (slope s a) (cartMat K μ a * T) =
      trW μ (coeff s) ((X a * X (-a) + X (-a) * X a) * T) := by
  have h : X (-a) * X a * T = X (-a) * T * X a := by
    rw [mul_assoc, ← hT a ha, ← mul_assoc]
  rw [← hr.cor _ ha, sub_mul, add_mul, h, mul_assoc (X a) (X (-a)) T, trW_sub, trW_add]
  have hm := hr.trW_swap ha hs (X (-a) * T)
  linear_combination hm

def positives : Finset L := ACG.posList.toFinset

theorem rt_of_pos {a : L} (ha : a ∈ positives) : Rt a :=
  (mem_posList.mp (List.mem_toFinset.mp ha)).1

theorem RootRep.trW_cas (hr : RootRep μ X) (hT : Central X T) :
    trW μ (coeff positives) (cas μ X * T) = 0 := by
  rw [cas, sub_mul, trW_sub, trW_diag, sum_roots (fun a => X a * X (-a)), Finset.sum_mul,
    trW_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [neg_neg]
  exact hr.trW_pair hT (rt_of_pos ha) ha

variable [CharZero K]

theorem RootRep.trW_proj (hr : RootRep μ X) (hT : Central X T)
    (he : cas μ X * (cas μ X * T) = cas μ X) :
    trW μ (coeff positives) (1 - cas μ X * T) =
      (coeff positives 0 : K) * (Module.finrank K (killed X) : K) := by
  rw [← hr.proj_trace hT he, Matrix.trace, Finset.mul_sum]
  unfold trW
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (coeff positives 0 : K) * (1 - cas μ X * T) i i
  by_cases h : (1 - cas μ X * T) i i = 0
  · rw [h, mul_zero, mul_zero]
  rw [hr.proj_weight hT he i h]

theorem RootRep.constant_term (hr : RootRep μ X) :
    ∑ i, coeff positives (μ i) =
      (Module.finrank K (killed X) : ℤ) * coeff positives 0 := by
  obtain ⟨T,hT,he⟩ := hr.inverse
  have ht := hr.trW_proj hT he
  rw [trW_sub, hr.trW_cas hT, sub_zero] at ht
  apply Int.cast_injective (α := K)
  rw [Int.cast_mul, Int.cast_natCast, mul_comm, ← ht, trW, Int.cast_sum]
  simp only [Matrix.one_apply_eq, mul_one]

end AQ.Weyl
