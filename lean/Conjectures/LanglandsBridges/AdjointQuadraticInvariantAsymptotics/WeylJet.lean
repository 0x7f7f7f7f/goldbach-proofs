import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylAction

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
Polynomial differentiation over the given field. Testing against arbitrary
linear forms avoids choosing a grading or a basis on the entire quotient.
-/

open Polynomial

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K} {a : L}

def step (hf : Model K f) (ha : Rt a) (t : K) : Alg K →ₐ[K] Alg K :=
  move hf (aut_x ha t)

theorem step_zero (hf : Model K f) (ha : Rt a) (v : Alg K) : step hf ha 0 v = v :=
  move_id hf (x_zero K a) v

theorem step_add (hf : Model K f) (ha : Rt a) (s t : K) (v : Alg K) :
    step hf ha (s + t) v = step hf ha s (step hf ha t v) := by
  unfold step
  rw [← move_mul]
  have e := x_add a ha s t
  exact (show ∀ (h k : Op K) (hh : Aut h) (hk : Aut k), h = k → move hf hh v = move hf hk v
    from fun h k hh hk he => by subst k; rfl) _ _ _ _ e.symm

theorem step_emb (hf : Model K f) (ha : Rt a) (t : K) (v : Space K) :
    step hf ha t (emb hf v) = emb hf v + t • emb hf (rootOp K a v) +
      t^2 • emb hf (quad K a v) := by
  rw [step, move_emb, x_apply, map_add, map_add, map_smul, map_smul]
  rfl

theorem step_root (hf : Model K f) (ha : Rt a) (t : K) (v : Space K) :
    step hf ha t (emb hf (rootOp K a v)) =
      emb hf (rootOp K a v) + (2 * t) • emb hf (quad K a v) := by
  rw [step_emb, ← mul_apply_eq_comp (rootOp K a) (rootOp K a),
    ← mul_apply_eq_comp (quad K a) (rootOp K a), rootOp_sq K ha,
    quad_rootOp K ha, LinearMap.smul_apply, LinearMap.zero_apply, map_zero,
    smul_zero, add_zero, map_smul, smul_smul, mul_comm t]

def Jet (hf : Model K f) (ha : Rt a) (z y : Alg K) : Prop :=
  ∀ p : Module.Dual K (Alg K), ∃ F : Polynomial K,
    (∀ t, F.eval t = p (step hf ha t z)) ∧
    ∀ t, (derivative F).eval t = p (step hf ha t y)

variable {hf : Model K f} {ha : Rt a} {z w y u : Alg K}

theorem Jet.unique (h₁ : Jet hf ha z y) (h₂ : Jet hf ha z u) : y = u := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro p
  obtain ⟨F,hF,hF'⟩ := h₁ p
  obtain ⟨G,hG,hG'⟩ := h₂ p
  have e : F = G := Polynomial.funext (fun t => (hF t).trans (hG t).symm)
  subst G
  have h := (hF' 0).symm.trans (hG' 0)
  rw [step_zero, step_zero] at h
  rw [map_sub, h, sub_self]

theorem Jet.add (h₁ : Jet hf ha z y) (h₂ : Jet hf ha w u) : Jet hf ha (z+w) (y+u) := by
  intro p
  obtain ⟨F,hF,hF'⟩ := h₁ p
  obtain ⟨G,hG,hG'⟩ := h₂ p
  refine ⟨F+G,fun t => ?_,fun t => ?_⟩
  · rw [eval_add, hF, hG, map_add, map_add]
  · rw [derivative_add, eval_add, hF', hG', map_add, map_add]

theorem Jet.smul (h : Jet hf ha z y) (c : K) : Jet hf ha (c • z) (c • y) := by
  intro p
  obtain ⟨F,hF,hF'⟩ := h p
  refine ⟨C c * F,fun t => ?_,fun t => ?_⟩
  · rw [eval_mul, eval_C, hF, map_smul, map_smul, smul_eq_mul]
  · rw [derivative_C_mul, eval_mul, eval_C, hF', map_smul, map_smul, smul_eq_mul]

theorem jet_one (hf : Model K f) (ha : Rt a) : Jet hf ha 1 0 := by
  intro p
  exact ⟨C (p 1), fun t => by rw [eval_C, map_one (step hf ha t)],
    fun t => by rw [derivative_C, eval_zero, map_zero, map_zero]⟩

theorem Jet.cons (h : Jet hf ha z y) (v : Space K) :
    Jet hf ha (emb hf v * z) (emb hf (rootOp K a v) * z + emb hf v * y) := by
  intro p
  obtain ⟨F,hF,hF'⟩ := h (p.comp (LinearMap.mulLeft K (emb hf v)))
  obtain ⟨G,hG,hG'⟩ := h (p.comp (LinearMap.mulLeft K (emb hf (rootOp K a v))))
  obtain ⟨H,hH,hH'⟩ := h (p.comp (LinearMap.mulLeft K (emb hf (quad K a v))))
  refine ⟨F + X * G + X ^ 2 * H, fun t => ?_, fun t => ?_⟩
  · simp only [eval_add, eval_mul, eval_X, eval_pow, hF, hG, hH, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, map_mul, step_emb, add_mul, smul_mul_assoc, map_add, map_smul,
      smul_eq_mul]
  · simp only [map_add, map_mul, step_root]
    simp only [derivative_mul, derivative_X, derivative_X_pow, Nat.cast_ofNat,
      eval_add, eval_mul, eval_X, eval_C, eval_pow, eval_one, hF', hG, hG', hH, hH',
      LinearMap.comp_apply, LinearMap.mulLeft_apply, step_emb, add_mul,
      smul_mul_assoc, map_add, map_smul, smul_eq_mul]
    ring

theorem jet_exists (hf : Model K f) (ha : Rt a) (z : Alg K) : ∃ y, Jet hf ha z y := by
  induction z using emb_induction hf with
  | ho => exact ⟨0,jet_one hf ha⟩
  | ha z w hz hw =>
    obtain ⟨y,hy⟩ := hz
    obtain ⟨u,hu⟩ := hw
    exact ⟨_,hy.add hu⟩
  | hs c z hz =>
    obtain ⟨y,hy⟩ := hz
    exact ⟨_,hy.smul c⟩
  | hm v z hz =>
    obtain ⟨y,hy⟩ := hz
    exact ⟨_,hy.cons v⟩

def diff (hf : Model K f) (ha : Rt a) : Module.End K (Alg K) where
  toFun z := (jet_exists hf ha z).choose
  map_add' z w := (jet_exists hf ha _).choose_spec.unique
    ((jet_exists hf ha z).choose_spec.add (jet_exists hf ha w).choose_spec)
  map_smul' c z := (jet_exists hf ha _).choose_spec.unique
    ((jet_exists hf ha z).choose_spec.smul c)

theorem jet_diff (hf : Model K f) (ha : Rt a) (z : Alg K) : Jet hf ha z (diff hf ha z) :=
  (jet_exists hf ha z).choose_spec

theorem diff_one (hf : Model K f) (ha : Rt a) : diff hf ha 1 = 0 :=
  (jet_diff hf ha _).unique (jet_one hf ha)

theorem diff_cons (hf : Model K f) (ha : Rt a) (v : Space K) (z : Alg K) :
    diff hf ha (emb hf v * z) =
      emb hf (rootOp K a v) * z + emb hf v * diff hf ha z :=
  (jet_diff hf ha _).unique ((jet_diff hf ha z).cons v)

theorem diff_emb (hf : Model K f) (ha : Rt a) (v : Space K) :
    diff hf ha (emb hf v) = emb hf (rootOp K a v) := by
  simpa only [mul_one, diff_one, mul_zero, add_zero] using diff_cons hf ha v 1

theorem diff_fixed (hf : Model K f) (ha : Rt a) (z : Alg K) :
    diff hf ha z = 0 ↔ ∀ t, step hf ha t z = z := by
  constructor
  · intro h t
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro p
    obtain ⟨F,hF,hF'⟩ := jet_diff hf ha z p
    have hd : derivative F = 0 := by
      apply Polynomial.funext
      intro u
      rw [hF',h,map_zero,map_zero,eval_zero]
    have hc : F.eval t = F.eval 0 := by rw [eq_C_of_derivative_eq_zero hd, eval_C, eval_C]
    rw [hF, hF, step_zero] at hc
    rw [map_sub, hc, sub_self]
  · intro h
    apply (jet_diff hf ha z).unique
    intro p
    exact ⟨C (p z), fun t => by rw [eval_C,h],
      fun t => by rw [derivative_C, eval_zero, map_zero, map_zero]⟩

end AQ.Weyl
