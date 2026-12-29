import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Primitive
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Frames

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ.Dynkin

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  {hf : Model K f}

theorem word_mem (hf : Model K f) (w : List Letter) : valWord hf w ∈ graded hf w.length :=
  Submodule.subset_span ⟨w,rfl,rfl⟩

theorem high_D_word (hf : Model K f) (w : List Letter) {j : ℕ}
    (hj : w.length ≤ j) (p : Module.Dual K (Alg K)) : D j p (valWord hf w) = 0 := by
  induction w generalizing j p with
  | nil => rw [valWord_nil,D_one]
  | cons a w ih =>
    rw [List.length_cons] at hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [valWord_cons,D_mul_succ,ih (by omega),ih (by omega),mul_zero,smul_zero,add_zero]

theorem high_D {x : Alg K} {n j : ℕ} (hx : x ∈ graded hf n) (hj : n ≤ j)
    (p : Module.Dual K (Alg K)) : D j p x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨w,rfl,rfl⟩ := h; exact high_D_word hf w hj p
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul _ _ _ ha => rw [map_smul,ha,smul_zero]

theorem graded_D_word (hf : Model K f) (w : List Letter) (j : ℕ)
    (p : Module.Dual K (Alg K)) : D j p (valWord hf w) ∈ graded hf (w.length-(j+1)) := by
  induction w generalizing j p with
  | nil => rw [valWord_nil,D_one]; exact Submodule.zero_mem _
  | cons a w ih =>
    rw [List.length_cons,valWord_cons]
    have hv : letter K (rootVec hf a) ∈ graded hf 1 := part_le hf _ _ (letter_part hf a)
    have h (j : ℕ) : letter K (rootVec hf a) * D j p (valWord hf w) ∈
        graded hf (w.length+1-(j+1)) := by
      by_cases hj : w.length ≤ j
      · rw [high_D_word hf w hj,mul_zero]; exact Submodule.zero_mem _
      rw [show w.length+1-(j+1)=1+(w.length-(j+1)) by omega]
      exact graded_mul hv (ih j p)
    cases j with
    | zero =>
      rw [D_mul_zero (word_mem hf w)]
      apply Submodule.add_mem
      · exact Submodule.neg_mem _ (h 0)
      · rw [Nat.add_sub_cancel]
        exact Submodule.smul_mem _ _ (word_mem hf w)
    | succ j =>
      rw [D_mul_succ]
      apply Submodule.add_mem
      · exact Submodule.smul_mem _ _ (h (j+1))
      · rw [Nat.succ_sub_succ_eq_sub]
        exact ih _ _

theorem graded_D {x : Alg K} {n : ℕ} (hx : x ∈ graded hf n) (j : ℕ)
    (p : Module.Dual K (Alg K)) : D j p x ∈ graded hf (n-(j+1)) := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨w,rfl,rfl⟩ := h; exact graded_D_word hf w j p
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem vanishing_D_word (hf : Model K f) (w : List Letter) {j : ℕ}
    (p : Module.Dual K (Alg K)) (hp : ∀ y ∈ layers K j, p y = 0) :
    D j p (valWord hf w) = 0 := by
  induction w generalizing j p with
  | nil => rw [valWord_nil,D_one]
  | cons a w ih =>
    rw [valWord_cons]
    cases j with
    | zero =>
      rw [D_mul_zero (word_mem hf w),ih p hp, hp _ ⟨_,rfl⟩,zero_smul,mul_zero,neg_zero,add_zero]
    | succ j =>
      rw [D_mul_succ, ih p hp, ih (p.comp (comm (j+1) (letter K (rootVec hf a)))) (fun b hb => hp (comm (j+1) (letter K (rootVec hf a)) b) (comm_layer j _ hb)),
        mul_zero,smul_zero,add_zero]

theorem D_expand {x : Alg K} {n : ℕ} (hx : x ∈ graded hf n) (j : ℕ)
    (p : Module.Dual K (Alg K)) :
    D j p x = ∑ a, p (basisLetter hf j a) • D j (dualLetter hf j a) x := by
  let q : Module.Dual K (Alg K) := p - ∑ a, p (basisLetter hf j a) • dualLetter hf j a
  have hq (y) (hy : y ∈ layers K j) : q y = 0 := by
    have h := congrArg p (sum_layer hf hy)
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    simp only [q,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [sub_eq_zero,←h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hz : D j q x = 0 := by
    induction hx using Submodule.span_induction with
    | mem z h => obtain ⟨w,_,rfl⟩ := h; exact vanishing_D_word hf w q hq
    | zero => exact map_zero _
    | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
    | smul _ _ _ ha => rw [map_smul,ha,smul_zero]
  change (run K x).2 j q = 0 at hz
  rw [show q = p - ∑ a, p (basisLetter hf j a) • dualLetter hf j a from rfl,
    map_sub,map_sum,sub_eq_zero] at hz
  simp only [map_smul] at hz
  exact hz

end ATQ.Dynkin
