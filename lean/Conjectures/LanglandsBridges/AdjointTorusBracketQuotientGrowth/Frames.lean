import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Layers
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Torus

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG EIC

namespace ATQ

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}

def lBasis (hf : Model K f) (j : ℕ) : Module.Basis (Idx K j) K (layers K j) :=
  (layer_basis hf j).choose

def μ (hf : Model K f) (j : ℕ) : Idx K j → EIC.L :=
  (layer_basis hf j).choose_spec.choose

def basisLetter (hf : Model K f) (j : ℕ) (a : Idx K j) := (lBasis hf j a).val

theorem homogeneous_basis (hf : Model K f) (j : ℕ) :
    Homogeneous (n := j+1) hf (lBasis hf j) (μ hf j) :=
  (layer_basis hf j).choose_spec.choose_spec

theorem basisLetter_part (hf : Model K f) (j : ℕ) (a : Idx K j) :
    basisLetter hf j a ∈ part hf (j+1) (μ hf j a) :=
  homogeneous_basis hf j a

theorem basisLetter_mem (hf : Model K f) (j : ℕ) (a : Idx K j) :
    basisLetter hf j a ∈ layers K j := (lBasis hf j a).property

theorem basisLetter_graded (hf : Model K f) (j : ℕ) (a : Idx K j) :
    basisLetter hf j a ∈ graded hf (j+1) := layer_le hf j (basisLetter_mem hf j a)

omit [CharZero K] in
private theorem extend_coord {V : Type} [AddCommGroup V] [Module K V] {P : Submodule K V}
    {ι : Type} (B : Module.Basis ι K P) (i : ι) :
    ∃ p : Module.Dual K V, ∀ x : P, p x.val = B.repr x i := by
  obtain ⟨p,hp⟩ := (B.coord i).exists_extend
  exact ⟨p,fun x => LinearMap.congr_fun hp x⟩

def dualLetter (hf : Model K f) (j : ℕ) (a : Idx K j) : Module.Dual K (Alg K) :=
  (extend_coord (K := K) (V := Alg K) (P := layers K j) (lBasis hf j) a).choose

theorem dualLetter_mem (hf : Model K f) {j : ℕ} (a : Idx K j) (x : layers K j) :
    dualLetter hf j a x.val = (lBasis hf j).repr x a :=
  (extend_coord (K := K) (V := Alg K) (P := layers K j) (lBasis hf j) a).choose_spec x

theorem dualLetter_self (hf : Model K f) (j : ℕ) (a : Idx K j) :
    dualLetter hf j a (basisLetter hf j a) = 1 := by
  rw [basisLetter,dualLetter_mem,Module.Basis.repr_self_apply,ite_eq_left rfl]

theorem sum_layer (hf : Model K f) {j : ℕ} {x : Alg K} (hx : x ∈ layers K j) :
    ∑ a, dualLetter hf j a x • basisLetter hf j a = x := by
  let z : layers K j := ⟨x,hx⟩
  have h := congrArg (layers K j).subtype ((lBasis hf j).sum_repr z)
  simp only [map_sum,map_smul,Submodule.subtype_apply,← dualLetter_mem] at h
  exact h

private theorem coords_normal_exists (hf : Model K f) (n : ℕ) (a : NormWord n) :
    ∃ p : Module.Dual K (Alg K), ∀ b : NormWord n,
      p (valWord hf b.val) = if b = a then 1 else 0 := by
  obtain ⟨φ,hφ,_,hh⟩ := Rows.interpolate std_poset (rootBasis_ok hf) n
    (fun w => if w = a.val then 1 else 0)
  obtain ⟨p,hp⟩ := Rows.through_quotient hf hφ
  refine ⟨p,fun b => ?_⟩
  rw [hp,hh _ b.property.1 b.property.2]
  simp [Subtype.val_inj]

def coordN (hf : Model K f) (n : ℕ) (a : NormWord n) : Module.Dual K (Alg K) :=
  (coords_normal_exists hf n a).choose

theorem coordN_apply (hf : Model K f) (n : ℕ) (a b : NormWord n) :
    coordN hf n a (valWord hf b.val) = if b = a then 1 else 0 :=
  (coords_normal_exists hf n a).choose_spec b

theorem coordN_self (hf : Model K f) (n : ℕ) (a : NormWord n) :
    coordN hf n a (valWord hf a.val) = 1 := by rw [coordN_apply,ite_eq_left rfl]

theorem normWord_mem (hf : Model K f) (n : ℕ) (a : NormWord n) :
    valWord hf a.val ∈ graded hf n :=
  Submodule.subset_span ⟨a.val,a.property.1,rfl⟩

theorem normWord_part (hf : Model K f) (n : ℕ) (a : NormWord n) :
    valWord hf a.val ∈ part hf n (weight a.val) :=
  Submodule.subset_span ⟨a.val,a.property.1,rfl,rfl⟩

theorem sum_graded (hf : Model K f) {n : ℕ} [Fintype (NormWord n)] {x : Alg K}
    (hx : x ∈ graded hf n) :
    ∑ a, coordN hf n a x • valWord hf a.val = x := by
  rw [← normal_span] at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,rfl⟩ := h
    simp only [coordN_apply,ite_smul,one_smul,zero_smul]
    rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add,add_smul,Finset.sum_add_distrib,hx,hy]
  | smul _ _ _ hx =>
    simp only [map_smul,smul_eq_mul,mul_smul,← Finset.smul_sum,hx]

theorem coordN_weight (hf : Model K f) {n : ℕ} (a : NormWord n)
    {x : Alg K} {b : EIC.L} (hx : x ∈ part hf n b) (hn : coordN hf n a x ≠ 0) :
    weight a.val = b := by
  by_contra h
  obtain ⟨F,c,d,hne,hc,hd,hh⟩ := separate_weights hf h
  have he (z : Alg K) (hz : z ∈ graded hf n) :
      coordN hf n a (F z) = c * coordN hf n a z := by
    rw [← normal_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hm =>
      obtain ⟨w,rfl⟩ := hm
      by_cases hw : w = a
      · subst w
        rw [hc _ _ (normWord_part hf n a),map_smul,smul_eq_mul]
      obtain ⟨e,he⟩ := hh (weight w.val)
      rw [he _ _ (normWord_part hf n w),map_smul,smul_eq_mul,coordN_apply,ite_eq_right hw,
        mul_zero,mul_zero]
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add,map_add,hu,hv,map_add,mul_add]
    | smul _ _ _ hu => rw [map_smul,map_smul,hu,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have he' := he x (part_le hf _ _ hx)
  rw [hd _ _ hx,map_smul,smul_eq_mul] at he'
  exact hne (mul_right_cancel₀ hn he'.symm)

end ATQ
