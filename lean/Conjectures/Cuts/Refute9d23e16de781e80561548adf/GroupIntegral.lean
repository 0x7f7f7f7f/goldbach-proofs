import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockResum

open MeasureTheory Finset

namespace P61.Base
noncomputable section

variable (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (H : ℕ → ℝ → ℝ)

def groupIntegrand {k : ℕ} (u : Word k) (a : Bool) (j d : ℕ)
    (i : ℕ × ℤ) (y : ℝ) : ℂ :=
  let D := B.alternating v p H
  (H (j+1) y * D.prefixWeight (List.ofFn u) a y) •
    (D.response k j d i y * B.osc k i y)

def groupIntegral (k j d : ℕ) (i : ℕ × ℤ) : ℂ :=
  ∑ u : Word k, ∑ a : Bool, Blocks.sign a •
    (B.prefixPhase (List.ofFn u) a j i *
      ∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), B.groupIntegrand v p H u a j d i y)

private def groupSource {k : ℕ} (u : Word k) (a : Bool) (j d : ℕ)
    (i : ℕ × ℤ) (x : ℝ) : ℂ :=
  ∑ b : Bool, ∑ t : Word d, (B.alternating v p H).piece k j i
    (blockWord (List.ofFn u) a j b (List.ofFn t)) x

private theorem groupSource_start {k : ℕ} (u : Word k) (a : Bool) (j d : ℕ)
    (i : ℕ × ℤ) (y : ℝ) :
    (B.q ^ (k+1))⁻¹ • B.groupSource v p H u a j d i (B.start (List.ofFn u) a y) =
      Blocks.sign a • (B.prefixPhase (List.ofFn u) a j i *
        B.groupIntegrand v p H u a j d i y) := by
  simpa only [List.length_ofFn, groupSource, groupIntegrand] using
    B.sum_transform_piece v p H (List.ofFn u) a j d i y

private theorem integrable_prestate_complex (a : Bool) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun y => f (B.prestate a y)) :=
  (measurePreserving_sub_right volume ((1 + B.q) * (bit a - 1 / 2))).integrable_comp_of_integrable
    (g := fun x => f (x / -B.q)) (hf.comp_div (neg_ne_zero.mpr B.q_pos.ne'))

theorem integrable_before (u : List Bool) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun y => f (B.before u y)) := by
  induction u generalizing f with
  | nil => simpa only [before] using hf
  | cons a u ih =>
    simpa only [before] using ih (f := fun x => f (B.prestate a x))
      (B.integrable_prestate_complex a hf)

theorem integrable_start (u : List Bool) (a : Bool) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun y => f (B.start u a y)) :=
  B.integrable_prestate_complex a (f := fun y => f (B.before u y)) (B.integrable_before u hf)

namespace Initial

variable {B v p H} {δ κ : ℝ} {A : ℕ → ℝ} {k : ℕ}

private theorem integrable_blockWord (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (u : Word k) (a : Bool) (j : ℕ) (i : ℕ × ℤ) (b : Bool) {d : ℕ} (t : Word d) :
    Integrable ((B.alternating v p H).piece k j i
      (blockWord (List.ofFn u) a j b (List.ofFn t))) := by
  have c := s.correction B h.δpos h.κpos
  refine BlockKernel.integrable_piece (h.regular c) (h.deletes c) (h.controlled c) k j i _ ?_
  rw [blockWord_length, List.length_ofFn, List.length_ofFn]
  omega

theorem integrable_groupIntegrand (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (u : Word k) (a : Bool) (j d : ℕ) (i : ℕ × ℤ) :
    Integrable (B.groupIntegrand v p H u a j d i) := by
  have hi : Integrable (B.groupSource v p H u a j d i) :=
    integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun t _ =>
      h.integrable_blockWord s u a j i b t
  have ht := (B.integrable_start (List.ofFn u) a hi).fun_smul ((B.q ^ (k+1))⁻¹)
  have ha : Blocks.sign a ≠ 0 := by cases a <;> simp [Blocks.sign]
  have hp : IsUnit (B.prefixPhase (List.ofFn u) a j i) :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [prefixPhase, norm_e]; exact one_ne_zero))
  simp only [B.groupSource_start, integrable_fun_smul_iff ha, integrable_const_mul_iff hp] at ht
  exact ht

theorem group_integral (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (k j d : ℕ) (i : ℕ × ℤ) :
    (B.alternating v p H).group (k+j+2+d) k j i = B.groupIntegral v p H k j d i := by
  rw [B.group_ones, groupIntegral]
  refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => ?_
  have hs (y : ℝ) (hy : y ∉ Set.Icc (-(1/2 : ℝ)) (1/2)) :
      B.groupIntegrand v p H u a j d i y = 0 := by
    have hz : H (j+1) y = 0 := by
      by_contra hn
      exact hy (abs_le.mp (s.support _ _ hn))
    simp only [groupIntegrand, hz, zero_mul, zero_smul]
  have hi (b : Bool) (t : Word d) (_ : t ∈ univ) := h.integrable_blockWord s u a j i b t
  calc
    _ = ∫ x, B.groupSource v p H u a j d i x := by
      unfold groupSource
      rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (hi b))]
      exact sum_congr rfl fun b _ => (integral_finsetSum _ (hi b)).symm
    _ = _ := by
      rw [B.integral_start (List.ofFn u) a (B.groupSource v p H u a j d i),
        List.length_ofFn, ← integral_smul]
      simp_rw [B.groupSource_start]
      rw [integral_smul, integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero hs]

theorem expansion_integral (h : B.Initial v p δ κ) (s : SmallBlocks H δ κ A)
    (L : ℕ) (i : ℕ × ℤ) :
    B.blockCoeff v p H L i - B.blockCoeff v p 0 L i =
      ∑ k ∈ range L, ∑ j ∈ range (L - (k+1)), B.groupIntegral v p H k j (L-(k+j+2)) i := by
  rw [h.expansion s]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j hj => ?_
  have hl : k+j+2 ≤ L := by
    have := mem_range.mp hj
    omega
  rw [← h.group_integral s, Nat.add_sub_of_le hl]

end Initial
end
end P61.Base
