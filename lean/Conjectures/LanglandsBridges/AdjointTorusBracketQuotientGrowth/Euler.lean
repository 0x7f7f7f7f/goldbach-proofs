import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Lowering

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ.Dynkin

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f)

/-- The part of the Euler operator with the projected Lie word of degree j+1. -/
def term (j : ℕ) (x : Alg K) : Alg K :=
  ∑ a, basisLetter hf j a * D j (dualLetter hf j a) x

def crossed (j : ℕ) (v : V8 K) (x : Alg K) : Alg K :=
  ∑ a, ((-1:K)^(j+1)) • (basisLetter hf j a * (letter K v * D j (dualLetter hf j a) x))

theorem term_zero {n : ℕ} {x : Alg K} (hx : x ∈ graded hf n) (v : V8 K) :
    term hf 0 (letter K v*x) = crossed hf 0 v x + letter K v * x := by
  have hv : letter K v ∈ layers K 0 := ⟨v,rfl⟩
  have he := congrArg (fun y : Alg K => y * x) (sum_layer hf hv)
  change (∑ a, _ • basisLetter hf 0 a) * x = letter K v * x at he
  rw [Finset.sum_mul] at he
  unfold term crossed
  conv_rhs => rw [← he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [D_mul_zero hx,mul_add,alg_mul_neg,mul_smul_comm,smul_mul_assoc,pow_one,alg_neg_smul,
    one_smul]

theorem term_succ {n : ℕ} {x : Alg K} (hx : x ∈ graded hf n) (v : V8 K) (j : ℕ) :
    term hf (j+1) (letter K v*x) =
      crossed hf (j+1) v x + (letter K v * term hf j x - crossed hf j v x) := by
  have h (a : Idx K j) := sum_layer hf
    (comm_layer j v (basisLetter_mem hf j a))
  unfold term crossed
  simp only [D_mul_succ,mul_add,mul_smul_comm,Finset.sum_add_distrib]
  congr 1
  have hD (a : Idx K (j+1)) := D_expand hx j ((dualLetter hf (j+1) a).comp (comm (j+1) (letter K v)))
  simp only [hD, Finset.mul_sum, mul_smul_comm, LinearMap.comp_apply]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => simp only [← smul_mul_assoc, ← Finset.sum_mul]
  rw [h a,comm_apply,alg_sub_mul,smul_mul_assoc,mul_assoc,mul_assoc]

theorem telescope {n : ℕ} {x : Alg K} (hx : x ∈ graded hf n) (v : V8 K) (m : ℕ) :
    ∑ j ∈ Finset.range (m+1), term hf j (letter K v*x) =
      crossed hf m v x + letter K v * (x + ∑ j ∈ Finset.range m, term hf j x) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one,Finset.sum_range_zero,add_zero,term_zero hf hx]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,term_succ hf hx,Finset.sum_range_succ,← add_assoc x,
      mul_add (letter K v) (x + _)]
    abel

theorem euler_word (w : List Letter) :
    ∑ j ∈ Finset.range w.length, term hf j (valWord hf w) =
      (w.length : K) • valWord hf w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h : crossed hf w.length (rootVec hf a) (valWord hf w) = 0 := by
      unfold crossed
      simp only [high_D_word hf w le_rfl, mul_zero,smul_zero,Finset.sum_const_zero]
    rw [List.length_cons,valWord_cons,telescope hf (word_mem hf w),h,zero_add,ih,
      mul_add,mul_smul_comm,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]

theorem euler {n : ℕ} {x : Alg K} (hx : x ∈ graded hf n) :
    ∑ j ∈ Finset.range n, term hf j x = (n : K) • x := by
  induction hx using Submodule.span_induction with
  | mem z h => obtain ⟨w,rfl,rfl⟩ := h; exact euler_word hf w
  | zero => simp [term]
  | add x y _ _ hx hy =>
    unfold term at *
    simp only [map_add,mul_add,Finset.sum_add_distrib,hx,hy,smul_add]
  | smul c x _ hx =>
    unfold term at *
    simp only [map_smul,mul_smul_comm,← Finset.smul_sum,hx,smul_comm _ c]

end ATQ.Dynkin
