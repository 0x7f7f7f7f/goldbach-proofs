import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Lift

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

/-!
A triangular representation of the quadratic quotient.  Its off-diagonal
coefficients extract the Dynkin projection in one component of the coproduct.
This permits a trace calculation without choosing an order on a Lie basis.
-/

noncomputable section
open scoped Classical
open ACG

namespace ATQ

variable {K : Type} [Field K]

def comm (j : ℕ) (x : Alg K) : Module.End K (Alg K) :=
  LinearMap.mulLeft K x - ((-1 : K)^j) • LinearMap.mulRight K x

theorem comm_apply (j : ℕ) (x y : Alg K) : comm j x y = x * y - ((-1 : K)^j) • (y * x) :=
  rfl

theorem alg_neg_smul (c : K) (z : Alg K) : (-c) • z = -(c • z) := neg_smul c z
theorem alg_mul_neg (a b : Alg K) : a * (-b) = -(a*b) := mul_neg a b
theorem alg_neg_mul (a b : Alg K) : (-a) * b = -(a*b) := neg_mul a b
theorem alg_sub_mul (a b c : Alg K) : (a-b) * c = a*c - b*c := sub_mul a b c
theorem alg_mul_sub (a b c : Alg K) : a * (b-c) = a*b - a*c := mul_sub a b c

namespace Dynkin

abbrev DState (K : Type) [Field K] := Alg K × (ℕ → (Module.Dual K (Alg K) →ₗ[K] Alg K))

def step (z : Alg K) (s : DState K) : DState K :=
  (z * s.1, fun j => ((-1 : K)^(j+1)) • ((LinearMap.mulLeft K z).comp (s.2 j)) +
    match j with
    | 0 => (Module.Dual.eval K (Alg K) z).smulRight s.1
    | k+1 => (s.2 k).comp (comm (k+1) z).dualMap)

theorem step_fst (z : Alg K) (s : DState K) : (step z s).1 = z * s.1 := rfl

theorem step_zero (z : Alg K) (s : DState K) (p : Module.Dual K (Alg K)) :
    (step z s).2 0 p = -(z * s.2 0 p) + p z • s.1 := by
  change ((-1 : K)^1) • (z * s.2 0 p) + p z • s.1 = _
  rw [pow_one,alg_neg_smul,one_smul]

theorem step_succ (z : Alg K) (s : DState K) (j : ℕ) (p : Module.Dual K (Alg K)) :
    (step z s).2 (j+1) p = ((-1 : K)^(j+2)) • (z * s.2 (j+1) p) +
      s.2 j (p.comp (comm (j+1) z)) := rfl

def advance (z : Alg K) : Module.End K (DState K) where
  toFun := step z
  map_add' x y := by
    apply Prod.ext
    · exact mul_add z x.1 y.1
    funext j
    apply LinearMap.ext
    intro p
    cases j with
    | zero =>
      change (step z (x+y)).2 0 p = (step z x).2 0 p + (step z y).2 0 p
      simp only [step_zero, Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.add_apply,
        smul_add, mul_add]
      abel
    | succ j =>
      change (step z (x+y)).2 (j+1) p = (step z x).2 (j+1) p + (step z y).2 (j+1) p
      simp only [step_succ, Prod.snd_add, Pi.add_apply, LinearMap.add_apply, mul_add, smul_add]
      abel
  map_smul' c x := by
    apply Prod.ext
    · exact mul_smul_comm c z x.1
    funext j
    apply LinearMap.ext
    intro p
    cases j with
    | zero =>
      change (step z (c • x)).2 0 p = c • (step z x).2 0 p
      simp only [step_zero, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, LinearMap.smul_apply,
        smul_add, smul_neg, mul_smul_comm, smul_comm _ c]
    | succ j =>
      change (step z (c • x)).2 (j+1) p = c • (step z x).2 (j+1) p
      simp only [step_succ, Prod.smul_snd, Pi.smul_apply, LinearMap.smul_apply,
        smul_add, mul_smul_comm, smul_comm _ c]

theorem comm_add (j : ℕ) (x y : Alg K) : comm j (x+y) = comm j x + comm j y := by
  ext z
  simp only [comm_apply, LinearMap.add_apply, add_mul, mul_add, smul_add]
  abel

theorem comm_smul (j : ℕ) (c : K) (x : Alg K) : comm j (c • x) = c • comm j x := by
  ext z
  simp only [comm_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_comm _ c]

def generator (K : Type) [Field K] : V8 K →ₗ[K] Module.End K (DState K) where
  toFun v := advance (letter K v)
  map_add' v w := by
    rw [map_add]
    apply LinearMap.ext
    intro s
    apply Prod.ext
    · exact add_mul _ _ _
    funext j
    apply LinearMap.ext
    intro p
    cases j with
    | zero =>
      change (step (_ + _) s).2 0 p = (step _ s).2 0 p + (step _ s).2 0 p
      simp only [step_zero, map_add, add_smul, add_mul]
      abel
    | succ j =>
      change (step (_ + _) s).2 (j+1) p = (step _ s).2 (j+1) p + (step _ s).2 (j+1) p
      simp only [step_succ, comm_add, LinearMap.comp_add, map_add, add_mul, smul_add]
      abel
  map_smul' c v := by
    rw [map_smul]
    apply LinearMap.ext
    intro s
    apply Prod.ext
    · exact smul_mul_assoc _ _ _
    funext j
    apply LinearMap.ext
    intro p
    cases j with
    | zero =>
      change (step (c • _) s).2 0 p = c • (step _ s).2 0 p
      simp only [step_zero, smul_mul_assoc, map_smul, smul_add, smul_neg, smul_eq_mul,
        mul_smul]
    | succ j =>
      change (step (c • _) s).2 (j+1) p = c • (step _ s).2 (j+1) p
      simp only [step_succ, comm_smul, LinearMap.comp_smul, map_smul, smul_mul_assoc,
        smul_add, smul_comm _ c]

private theorem sq_word {A : Type} [Ring A] [Algebra K A] {z : A} (hz : z * z = 0)
    (j : ℕ) (x : A) :
    z * (z * x - ((-1 : K)^j) • (x * z)) -
      ((-1 : K)^(j+1)) • ((z * x - ((-1 : K)^j) • (x * z)) * z) = 0 := by
  rw [pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add, mul_sub, sub_mul,
    ← mul_assoc, hz, zero_mul, smul_mul_assoc, mul_assoc x, hz, mul_zero,
    smul_zero, sub_zero, mul_smul_comm, ← mul_assoc, zero_sub, neg_add_cancel]

theorem sq_comm {z : Alg K} (hz : z * z = 0) (j : ℕ) (x : Alg K) :
    comm (j+1) z (comm j z x) = 0 :=
  sq_word (K := K) hz j x

theorem advance_sq {z : Alg K} (hz : z * z = 0) :
    advance z * advance z = 0 := by
  apply LinearMap.ext
  intro s
  change step z (step z s) = 0
  apply Prod.ext
  · simp only [step_fst, ← mul_assoc, hz, zero_mul, Prod.fst_zero]
  funext j
  apply LinearMap.ext
  intro p
  change (step z (step z s)).2 j p = 0
  cases j with
  | zero =>
    rw [step_zero, step_zero, step_fst, mul_add, alg_mul_neg, ← mul_assoc, hz, zero_mul,
      neg_zero, zero_add, mul_smul_comm, neg_add_cancel]
  | succ j =>
    rw [step_succ, step_succ, mul_add, mul_smul_comm, ← mul_assoc, hz, zero_mul,
      smul_zero, zero_add]
    cases j with
    | zero =>
      rw [step_zero, LinearMap.comp_apply, comm_apply, hz, smul_zero, sub_zero,
        map_zero, zero_smul, add_zero]
      norm_num
    | succ j =>
      rw [step_succ]
      have h : (p.comp (comm (j+1+1) z)).comp (comm (j+1) z) = 0 := by
        ext x
        simp only [LinearMap.comp_apply, sq_comm hz, map_zero, LinearMap.zero_apply]
      rw [h, map_zero, add_zero, pow_succ, mul_neg_one, alg_neg_smul, neg_add_cancel]

theorem gen_sq (v : V8 K) (hv : v ∈ X8 K) : generator K v * generator K v = 0 :=
  advance_sq (letter_sq_zero hv)

def action (K : Type) [Field K] : Alg K →ₐ[K] Module.End K (DState K) :=
  lift (generator K) gen_sq

theorem action_letter (v : V8 K) (s : DState K) :
    action K (letter K v) s = step (letter K v) s := by
  rw [action,lift_letter]
  rfl

end Dynkin
end ATQ
