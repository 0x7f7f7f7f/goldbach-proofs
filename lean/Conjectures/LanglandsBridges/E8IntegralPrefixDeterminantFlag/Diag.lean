import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Words

noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix
variable {k : Type} [Field k] (l : Lab) {M N : Mat (F k)} {u : L}

def T (d : L) : Mat (F k) := diagonal (fun j => mono (3 * ip (l.root j) d))

theorem TT (d d' : L) : l.T d * l.T d' = (l.T (d+d') : Mat (F k)) := by
  simp only [T,diagonal_mul_diagonal,mono_mul,ip_add_right,mul_add]
theorem T_zero : l.T 0 = (1 : Mat (F k)) := by
  simp [T,ip_zero_right,mono_zero]
theorem T_inv (d : L) : (l.T d : Mat (F k))⁻¹ = l.T (-d) :=
  inv_eq_right_inv (by rw [l.TT,add_neg_cancel,l.T_zero])

theorem T_left (d : L) (A : Mat (F k)) (i j : J) :
    (l.T d * A : Mat (F k)) i j = mono (3 * ip (l.root i) d) * A i j := diagonal_mul _ _ _ _
theorem T_right (d : L) (A : Mat (F k)) (i j : J) :
    (A * l.T d : Mat (F k)) i j = A i j * mono (3 * ip (l.root j) d) := mul_diagonal _ _ _ _

theorem TX (d a : L) (t : F k) :
    l.T d * l.X a t = l.X a (mono (3 * ip a d) * t) * l.T d := by
  apply Matrix.ext
  intro i j
  rw [l.T_left,l.T_right]
  have h₀ : mono (3 * ip (l.root i) d) * (if i = j then (1:F k) else 0) =
      (if i = j then 1 else 0) * mono (3 * ip (l.root j) d) := by
    split
    · subst j; simp
    · simp
  dsimp only [X,of_apply]
  rw [mul_add,add_mul,h₀]
  rw [add_right_inj]
  cases j with
  | inl q =>
    simp only [l.cart,ip_zero_left,mul_zero,mono_zero,mul_one]
    by_cases h : l.root i = a
    · rw [ite_eq_left h,ite_eq_left h,h]; ring
    · rw [ite_eq_right h,ite_eq_right h,mul_zero]
  | inr q =>
    by_cases h : l.root (.inr q) = -a
    · simp only [h,ite_true,ip_neg_left,mul_neg]
      have hx : mono (3 * ip a d) * mono (-(3 * ip a d)) = (1 : F k) := by
        rw [mono_mul,add_neg_cancel,mono_zero]
      cases i with
      | inl r =>
        simp only [l.cart,ip_zero_left,mul_zero,mono_zero,one_mul]
        conv_lhs => rw [← mul_one (-(a r : F k)*t),← hx]
        ring
      | inr r =>
        by_cases he : l.root (.inr r) = a
        · rw [ite_eq_left he,ite_eq_left he,he]
          conv_lhs => rw [← mul_one (t^2),← hx]
          ring
        · rw [ite_eq_right he,ite_eq_right he,mul_zero,zero_mul]
    rw [ite_eq_right h,ite_eq_right h]
    by_cases he : l.root i = a + l.root (.inr q)
    · rw [ite_eq_left he,ite_eq_left he,he,ip_add_left,mul_add,← mono_mul]
      by_cases he : D a (l.root (.inr q)) % 2 = 0 <;> simp only [he,ite_true,ite_false] <;> ring
    · rw [ite_eq_right he,ite_eq_right he,mul_zero,zero_mul]

variable {l}
abbrev Arc (l : Lab) (A : Mat (F k)) :=
  l.Wd (fun _ t => t ∈ base k ∧ t ∈ reg k) A
abbrev Neg (l : Lab) (A : Mat (F k)) :=
  l.Wd (fun a t => extNeg a ∧ t ∈ base k) A
abbrev Outside (l : Lab) (A : Mat (F k)) := l.Roots extNeg A

theorem Wd.reverse {K : Type} [Field K] {P : L → K → Prop} {Y : Mat K}
    (h : l.Wd P Y) (hn : ∀ a t, P a t → P a (-t)) :
    ∃ Z, l.Wd P Z ∧ Y * Z = 1 :=
  ⟨Y⁻¹,h.inv hn,h.mul_inv⟩

theorem arc_inv (h : l.Arc M) : l.Arc M⁻¹ := by
  obtain ⟨N,hn,e⟩ := h.reverse (fun _ _ hz => ⟨(base k).neg_mem hz.1,(reg k).neg_mem hz.2⟩)
  rw [Matrix.inv_eq_right_inv e]
  exact hn

theorem neg_inv (h : l.Neg M) : l.Neg M⁻¹ := by
  obtain ⟨N,hn,e⟩ := h.reverse (fun _ _ hz => ⟨hz.1,(base k).neg_mem hz.2⟩)
  rw [Matrix.inv_eq_right_inv e]
  exact hn

theorem outside (h : l.Neg M) : l.Outside M := h.mono (fun _ _ _ hz => hz.1)

set_option maxRecDepth 4096 in
theorem neg_T (h : l.Neg M) (d : L) :
    ∃ N, l.Neg N ∧ l.T d * M = N * l.T d := by
  induction h with
  | one => exact ⟨1,.one,by simp⟩
  | @step a t M ha ht _ ih =>
    obtain ⟨N,hN,e⟩ := ih
    refine ⟨l.X a (mono (3 * ip a d) * t) * N,
      .step ha ⟨ht.1,(base k).mul_mem (mono_base _) ht.2⟩ hN,?_⟩
    rw [← mul_assoc,l.TX,mul_assoc,e,mul_assoc]

theorem X_over {t : F k} {S : Subring (F k)} (ht : t ∈ S) (a : L) : Over S (l.X a t) := by
  intro i j
  cases j <;> cases i <;> dsimp only [X,of_apply]
  all_goals
    repeat' first
      | exact ht
      | exact S.neg_mem ht
      | exact S.one_mem
      | exact S.zero_mem
      | exact S.pow_mem ht 2
      | exact intCast_mem S _
      | apply S.add_mem
      | apply S.mul_mem
      | apply S.neg_mem
      | split

theorem arc_over (h : l.Arc M) : Over (reg k) M := by
  induction h with
  | one => exact .one _
  | step _ ht _ ih => exact (X_over ht.2 _).mul ih

theorem neg_over (h : l.Neg M) : Over (base k) M := by
  induction h with
  | one => exact .one _
  | step _ ht _ ih => exact (X_over ht.2 _).mul ih

theorem arc_vec (h : l.Arc M) {v : J → F k} (hv : ∀ i, v i ∈ reg k) (i : J) :
    (M *ᵥ v) i ∈ reg k := by
  simp only [mulVec,dotProduct]
  apply (reg k).sum_mem
  intro j _
  exact (reg k).mul_mem (arc_over h i j) (hv j)

end Flag8.Lab
