import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylDerive

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

open Matrix

variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {a b : L} {μ : ι → L}

def cartMat (K : Type) [Field K] (μ : ι → L) (a : L) : Matrix ι ι K :=
  diagonal fun i => (ip a (μ i) : K)

structure RootRep (μ : ι → L) (X : L → Matrix ι ι K) : Prop where
  null : ∀ a, ¬ Rt a → X a = 0
  cor : ∀ a, Rt a → X (-a) * X a - X a * X (-a) = cartMat K μ a
  comm : ∀ a b, Rt a → Rt b → b ≠ -a →
    X a * X b - X b * X a = sign K a b • X (a+b)
  shift : ∀ a, Rt a → ∀ i j, X a i j ≠ 0 → μ i = μ j + a

def killed (X : L → Matrix ι ι K) : Submodule K (ι → K) :=
  Submodule.ofLinearComb {v | ∀ a, Rt a → X a *ᵥ v = 0}
    ⟨0,fun _ _ => mulVec_zero _⟩ fun v hv w hw c d a ha => by
      rw [mulVec_add, mulVec_smul, mulVec_smul, hv a ha, hw a ha, smul_zero, smul_zero, add_zero]

variable {X : L → Matrix ι ι K}

omit [CharZero K] [DecidableEq ι] in
theorem mem_killed {v : ι → K} :
    v ∈ killed X ↔ ∀ a, Rt a → X a *ᵥ v = 0 := Iff.rfl

theorem root_test (h : ∀ a, Rt a → ip a b = 0) : b = 0 := by
  by_contra he
  have hp := ip_pos he
  rw [ip_expand] at hp
  simp only [fun i => h _ (rt_e i), mul_zero, Finset.sum_const_zero] at hp
  omega

theorem RootRep.zero_weight (hr : RootRep μ X) {v : ι → K} (hv : v ∈ killed X)
    (i : ι) (hi : v i ≠ 0) : μ i = 0 := by
  apply root_test
  intro a ha
  have h : cartMat K μ a *ᵥ v = 0 := by
    rw [← hr.cor a ha, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv a ha, hv _ (rt_neg ha),
      mulVec_zero, mulVec_zero, sub_self]
  have hh := congrFun h i
  rw [cartMat, mulVec_diagonal, Pi.zero_apply] at hh
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hi)

variable {f : V8 K →ₗ[K] Space K} {n : ℕ} {hf : Model K f}
    {B : Module.Basis ι K (ell K n)}

def rootE (hf : Model K f) (n : ℕ) (a : L) : Module.End K (ell K n) :=
  (rootD hf a).restrict fun _ hz => (acts_root hf a).on_layers hz

def corE (hf : Model K f) (n : ℕ) (ha : Rt a) : Module.End K (ell K n) :=
  (corD hf a).restrict fun _ hz => (acts_cor hf ha).on_layers hz

theorem corE_def (hf : Model K f) (n : ℕ) (ha : Rt a) :
    rootE hf n (-a) * rootE hf n a = corE hf n ha + rootE hf n a * rootE hf n (-a) := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change rootD hf (-a) (rootD hf a z.val) =
    (rootD hf (-a) (rootD hf a z.val) - rootD hf a (rootD hf (-a) z.val)) +
       rootD hf a (rootD hf (-a) z.val)
  rw [sub_add_cancel]

theorem rootE_bracket (hf : Model K f) (n : ℕ) (ha : Rt a) (hb : Rt b) (hne : b ≠ -a) :
    rootE hf n a * rootE hf n b =
      sign K a b • rootE hf n (a+b) + rootE hf n b * rootE hf n a := by
  apply LinearMap.ext
  intro z
  have h := LinearMap.congr_fun (rootD_bracket hf ha hb hne) z.val
  rw [LinearMap.sub_apply,sub_eq_iff_eq_add] at h
  exact Subtype.ext h

theorem corE_rootE (hf : Model K f) (n : ℕ) (ha : Rt a) (hb : Rt b) :
    corE hf n ha * rootE hf n b =
      (ip a b : K) • rootE hf n b + rootE hf n b * corE hf n ha := by
  apply LinearMap.ext
  intro z
  have h := LinearMap.congr_fun (corD_rootD hf ha hb) z.val
  rw [LinearMap.sub_apply,sub_eq_iff_eq_add] at h
  exact Subtype.ext h

def rootMat (hf : Model K f) (B : Module.Basis ι K (ell K n)) (a : L) : Matrix ι ι K :=
  LinearMap.toMatrixAlgEquiv B (rootE hf n a)

theorem corE_matrix (hw : Homogeneous hf B μ) (ha : Rt a) :
    LinearMap.toMatrixAlgEquiv B (corE hf n ha) = cartMat K μ a := by
  ext i j
  have h : corE hf n ha (B j) = (ip a (μ j) : K) • B j :=
    Subtype.ext (corD_part hf ha (hw j))
  rw [LinearMap.toMatrixAlgEquiv_apply, h, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self_apply, cartMat, diagonal_apply]
  by_cases e : i = j
  · subst i
    simp
  · simp [e, Ne.symm e]

theorem rootMat_shift (hw : Homogeneous hf B μ) (hb : Rt b)
    (i j : ι) (hn : rootMat hf B b i j ≠ 0) : μ i = μ j + b := by
  apply sub_eq_zero.mp
  apply root_test
  intro a ha
  have h := congrArg (LinearMap.toMatrixAlgEquiv B) (corE_rootE hf n ha hb)
  rw [map_add, map_mul, map_mul, map_smul, corE_matrix hw ha, ← sub_eq_iff_eq_add] at h
  have h' := congrArg (fun M : Matrix ι ι K => M i j) h
  change (cartMat K μ a * rootMat hf B b - rootMat hf B b * cartMat K μ a) i j =
    ((ip a b : K) • rootMat hf B b) i j at h'
  rw [Matrix.sub_apply, cartMat, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h'
  apply Int.cast_eq_zero (α := K) |>.mp
  rw [ip_sub_right, ip_add_right, Int.cast_sub, Int.cast_add]
  apply mul_right_cancel₀ hn
  rw [sub_mul, add_mul, zero_mul, mul_comm _ (rootMat hf B b i j)]
  linear_combination h'

theorem root_rep (hw : Homogeneous hf B μ) : RootRep μ (rootMat hf B) where
  null a hn := by
    have he : rootE hf n a = 0 := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change rootD hf a z.val = 0
      rw [rootD_not hf hn, LinearMap.zero_apply]
    rw [rootMat, he, map_zero]
  cor a ha := by
    have h := congrArg (LinearMap.toMatrixAlgEquiv B) (corE_def hf n ha)
    rw [map_add, map_mul, map_mul, corE_matrix hw ha, ← sub_eq_iff_eq_add] at h
    exact h
  comm a b ha hb hn := by
    have h := congrArg (LinearMap.toMatrixAlgEquiv B) (rootE_bracket hf n ha hb hn)
    rw [map_add, map_mul, map_mul, map_smul, ← sub_eq_iff_eq_add] at h
    exact h
  shift _ hb := rootMat_shift hw hb

theorem mat_killed (hf : Model K f) (B : Module.Basis ι K (ell K n)) (z : ell K n) :
    B.equivFun z ∈ killed (rootMat hf B) ↔ ∀ a, Rt a → rootD hf a z.val = 0 := by
  have he (a : L) :
      rootMat hf B a *ᵥ B.equivFun z = B.equivFun (rootE hf n a z) :=
    LinearMap.toMatrix_mulVec_repr B B _ _
  rw [mem_killed]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [he, map_eq_zero_iff _ B.equivFun.injective]
  exact Subtype.ext_iff

theorem killed_part (hw : Homogeneous hf B μ) {z : ell K n}
    (hz : B.equivFun z ∈ killed (rootMat hf B)) : z.val ∈ part hf n 0 := by
  have e := congrArg (ell K n).subtype (B.sum_repr z)
  rw [map_sum] at e
  change (∑ i, (ell K n).subtype (B.repr z i • B i)) = z.val at e
  rw [← e]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  by_cases h : B.repr z i = 0
  · rw [h, zero_smul]; exact Submodule.zero_mem _
  have hμ := (root_rep hw).zero_weight hz i h
  exact Submodule.smul_mem _ _ (hμ ▸ hw i)

theorem inv_iff_killed (hw : Homogeneous hf B μ) (z : ell K n) :
    z.val ∈ inv K n ↔ B.equivFun z ∈ killed (rootMat hf B) := by
  rw [mem_inv hf]
  constructor
  · intro h
    apply (mat_killed hf B z).mpr
    intro a ha
    rw [rootD_rt hf ha, diff_fixed]
    exact fun t => h.2 _ (aut_x ha t)
  · intro hz
    refine ⟨z.property,fun g hg => ?_⟩
    let P := fun g => ∀ hg : Aut g, move hf hg z.val = z.val
    have hd (h : Op K) (hh : Aut h) (hD : Diagonal h) : P h :=
      fun _ => move_diag hf hh hD (killed_part hw hz)
    have hx (h : Op K) (hh : Aut h) (c : L) (hc : Rt c) (t : K) (hm : P (x c t * h)) : P h := by
      have e := hm ((aut_x hc t).mul hh)
      rw [move_mul] at e
      have he := (mat_killed hf B z).mp hz c hc
      rw [rootD_rt hf hc,diff_fixed] at he
      have hs := congrArg (step hf hc (-t)) e
      change step hf hc (-t) (step hf hc t (move hf hh z.val)) = _ at hs
      rw [← step_add, neg_add_cancel, step_zero, he] at hs
      exact fun _ => hs
    exact aut_induction P hd hx hg hg

theorem inv_finrank (hw : Homogeneous hf B μ) :
    Module.finrank K (inv K n) = Module.finrank K (killed (rootMat hf B)) := by
  let M := (killed (rootMat hf B)).comap B.equivFun.toLinearMap
  have e : M.map (ell K n).subtype = inv K n := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (inv_iff_killed hw v).mpr hv
    · intro hz
      let v : ell K n := ⟨z,((mem_inv hf).mp hz).1⟩
      exact ⟨v,(inv_iff_killed hw v).mp hz,rfl⟩
  rw [← e, ← ((ell K n).equivSubtypeMap M).finrank_eq]
  exact (B.equivFun.ofSubmodule' _).finrank_eq

end AQ.Weyl
