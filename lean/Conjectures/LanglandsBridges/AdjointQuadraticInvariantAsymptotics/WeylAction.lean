import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylDiagonal
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Coordinates
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Lift

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
Carry the elementary automorphisms over to the quadratic quotient. In particular,
being fixed by every automorphism means exactly the condition on all lifts in
the original tensor algebra.
-/

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K} {g h : Op K}

def modelIso (hf : Model K f) : V8 K ≃ₗ[K] Space K :=
  LinearEquiv.ofBijective f (model_bijective hf)

theorem model_br (hf : Model K f) (u v : V8 K) :
    modelIso hf ⁅u,v⁆ = ad (modelIso hf u) (modelIso hf v) :=
  hf.2.2.2 u v

theorem model_inv_br (hf : Model K f) (u v : Space K) :
    (modelIso hf).symm (ad u v) = ⁅(modelIso hf).symm u, (modelIso hf).symm v⁆ := by
  apply (modelIso hf).injective
  rw [model_br, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

def asLie (hf : Model K f) (hg : Aut g) : V8 K ≃ₗ⁅K⁆ V8 K :=
  { ((modelIso hf).trans (LinearEquiv.ofBijective g hg.bij)).trans (modelIso hf).symm with
    map_lie' := by
      intro u v
      change (modelIso hf).symm (g (modelIso hf ⁅u,v⁆)) =
        ⁅(modelIso hf).symm (g (modelIso hf u)), (modelIso hf).symm (g (modelIso hf v))⁆
      rw [model_br, hg.br, model_inv_br] }

def asOp (hf : Model K f) (G : V8 K ≃ₗ⁅K⁆ V8 K) : Op K :=
  (((modelIso hf).symm.trans G.toLinearEquiv).trans (modelIso hf)).toLinearMap

theorem as_aut (hf : Model K f) (G : V8 K ≃ₗ⁅K⁆ V8 K) : Aut (asOp hf G) := by
  refine ⟨(((modelIso hf).symm.trans G.toLinearEquiv).trans (modelIso hf)).bijective, ?_⟩
  intro u v
  change modelIso hf (G ((modelIso hf).symm (ad u v))) =
    ad (modelIso hf (G ((modelIso hf).symm u))) (modelIso hf (G ((modelIso hf).symm v)))
  rw [model_inv_br, G.map_lie, model_br]

theorem as_lie_op (hf : Model K f) (G : V8 K ≃ₗ⁅K⁆ V8 K) :
    asLie hf (as_aut hf G) = G := by
  ext1 v
  change (modelIso hf).symm (modelIso hf (G ((modelIso hf).symm (modelIso hf v)))) = G v
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

omit [CharZero K] in
theorem lie_cone (G : V8 K ≃ₗ⁅K⁆ V8 K) (v : V8 K) (hv : v ∈ X8 K) : G v ∈ X8 K := by
  refine ⟨fun he => hv.1 (G.injective (he.trans (map_zero G).symm)), ?_⟩
  intro u
  obtain ⟨w,rfl⟩ := G.surjective u
  obtain ⟨z,hz⟩ := hv.2 w
  refine ⟨z,?_⟩
  have h := congrArg G hz
  rw [G.map_lie, G.map_lie, map_smul] at h
  exact h

def emb (hf : Model K f) : Space K →ₗ[K] Alg K :=
  (letter K).comp (modelIso hf).symm.toLinearMap

theorem emb_model (hf : Model K f) (v : V8 K) :
    emb hf (modelIso hf v) = letter K v := by
  change letter K ((modelIso hf).symm (modelIso hf v)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem emb_basis (hf : Model K f) (i : Letter) :
    emb hf (basisV K i) = letter K (rootVec hf i) := rfl

def move (hf : Model K f) (hg : Aut g) : Alg K →ₐ[K] Alg K :=
  AQ.lift ((letter K).comp (asLie hf hg).toLinearEquiv.toLinearMap)
    (fun v hv => letter_sq_zero (lie_cone _ v hv))

theorem move_quot (hf : Model K f) (hg : Aut g) (w : U K) :
    move hf hg (quot K w) = act K (asLie hf hg) w := rfl

theorem move_emb (hf : Model K f) (hg : Aut g) (v : Space K) :
    move hf hg (emb hf v) = emb hf (g v) := by
  change move hf hg (letter K ((modelIso hf).symm v)) = _
  rw [move, lift_letter]
  change letter K ((modelIso hf).symm (g (modelIso hf ((modelIso hf).symm v)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem move_mul (hf : Model K f) (hg : Aut g) (hh : Aut h) (z : Alg K) :
    move hf (hg.mul hh) z = move hf hg (move hf hh z) := by
  have he : move hf (hg.mul hh) = (move hf hg).comp (move hf hh) := by
    apply AQ.hom_ext
    intro v
    rw [← emb_model hf, move_emb, AlgHom.comp_apply, move_emb, move_emb]
    rfl
  rw [he, AlgHom.comp_apply]

theorem move_id (hf : Model K f) {hg : Aut g} (he : g = 1) (z : Alg K) :
    move hf hg z = z := by
  have h : move hf hg = AlgHom.id K (Alg K) := by
    apply AQ.hom_ext
    intro v
    rw [← emb_model hf, move_emb, he, one_apply_eq_self]
    rfl
  rw [h]
  rfl

theorem move_diag (hf : Model K f) (hg : Aut g) (hd : Diagonal g)
    {n : ℕ} {z : Alg K} (hz : z ∈ part hf n 0) : move hf hg z = z := by
  obtain ⟨χ,h₀,hχ,hgχ⟩ := hd
  have H (i : Letter) :
      move hf hg (letter K (rootVec hf i)) = χ (wtL i) • letter K (rootVec hf i) := by
    rw [← emb_basis, move_emb, hgχ, map_smul]
  rw [scale_part hf _ _ h₀ hχ H hz, h₀, one_smul]

theorem mem_inv (hf : Model K f) {n : ℕ} {z : Alg K} :
    z ∈ inv K n ↔ z ∈ ell K n ∧ ∀ (g : Op K) (hg : Aut g), move hf hg z = z := by
  constructor
  · intro hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      refine ⟨hz.1, fun g hg => ?_⟩
      obtain ⟨w,hw⟩ := quot_surjective K z
      rw [← hw, move_quot]
      exact hz.2 _ _ hw |>.trans hw.symm
    | zero => exact ⟨(ell K n).zero_mem, fun _ _ => map_zero _⟩
    | add x y _ _ hx hy =>
      exact ⟨(ell K n).add_mem hx.1 hy.1,fun _ _ => by rw [map_add,hx.2,hy.2]⟩
    | smul c x _ hx => exact ⟨(ell K n).smul_mem c hx.1, fun _ _ => by rw [map_smul,hx.2]⟩
  · rintro ⟨hz,hz'⟩
    apply Submodule.subset_span
    refine ⟨hz, fun G w hw => ?_⟩
    have h := hz' _ (as_aut hf G)
    rw [← hw, move_quot, as_lie_op] at h
    exact h.trans hw

omit [CharZero K] in
theorem alg_induction {P : Alg K → Prop} (ho : P 1)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ c : K, ∀ x, P x → P (c • x))
    (hm : ∀ v : V8 K, ∀ x, P x → P (letter K v * x)) (z : Alg K) : P z := by
  obtain ⟨w,rfl⟩ := quot_surjective K z
  suffices ∀ x, P x → P (quot K w * x) by simpa using this 1 ho
  induction w using TensorAlgebra.induction with
  | algebraMap r =>
    intro x hx
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact hs _ _ hx
  | ι v => exact hm v
  | add a b ia ib =>
    intro x hx
    rw [map_add, add_mul]
    exact ha _ _ (ia x hx) (ib x hx)
  | mul a b ia ib =>
    intro x hx
    rw [map_mul, mul_assoc]
    exact ia _ (ib _ hx)

theorem emb_induction (hf : Model K f) {P : Alg K → Prop} (ho : P 1)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ c : K, ∀ x, P x → P (c • x))
    (hm : ∀ v : Space K, ∀ x, P x → P (emb hf v * x)) (z : Alg K) : P z := by
  refine alg_induction ho ha hs ?_ z
  intro v x hx
  rw [← emb_model hf]
  exact hm _ _ hx

end AQ.Weyl
