import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Action
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Layers

/- The odd adjoint operators factor through the same quadratic relations
   as the letters. This gives the action without a presentation of the
   fixed Lie algebra's enveloping algebra. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ.Representation

variable {K : Type} [Field K]

abbrev State (K : Type) [Field K] := ℕ → Alg K

def step (z : Alg K) (s : State K) : State K
  | 0 => 0
  | j+1 => comm j z (s j)

def operator (v : V8 K) : Module.End K (State K) where
  toFun := step (letter K v)
  map_add' a b := by funext n; cases n <;> simp [step]
  map_smul' c a := by funext n; cases n <;> simp [step]

def reprLetter (K : Type) [Field K] : V8 K →ₗ[K] Module.End K (State K) where
  toFun := operator
  map_add' a b := by
    ext s n
    change step (letter K (a+b)) s n = step (letter K a) s n + step (letter K b) s n
    cases n <;> simp [step,Dynkin.comm_add]
  map_smul' c a := by
    ext s n
    change step (letter K (c • a)) s n = c • step (letter K a) s n
    cases n <;> simp [step,Dynkin.comm_smul]

theorem repr_sq (v : V8 K) (hv : v ∈ X8 K) :
    reprLetter K v * reprLetter K v = 0 := by
  ext s n
  change step (letter K v) (step (letter K v) s) n = 0
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => simp [step]
    | succ n => exact Dynkin.sq_comm (letter_sq_zero hv) n (s n)

def action (K : Type) [Field K] : Alg K →ₐ[K] Module.End K (State K) :=
  lift (reprLetter K) repr_sq

theorem action_letter (v : V8 K) (s : State K) (j : ℕ) :
    action K (letter K v) s (j+1) = comm j (letter K v) (s j) := by
  rw [action,lift_letter]
  rfl

theorem action_layer {z : Alg K} {m : ℕ} (hz : z ∈ layers K m) (s : State K) (j : ℕ) :
    action K z s (m+1+j) = comm ((m+1)*j) z (s j) := by
  induction m generalizing z s j with
  | zero =>
    obtain ⟨v,rfl⟩ := hz
    rw [Nat.add_comm,action_letter,Nat.zero_add,one_mul]
  | succ m ih =>
    rw [layers_succ] at hz
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨v,b,hb,rfl⟩ := h
      rw [Dynkin.signed_jacobi]
      conv_lhs => rw [comm_apply,map_sub,map_mul,map_smul,map_mul,LinearMap.sub_apply,
        LinearMap.smul_apply,Pi.sub_apply,Pi.smul_apply,mul_apply_eq_comp,mul_apply_eq_comp]
      rw [show m+1+1+j = m+1+j+1 by omega,action_letter,ih hb,
        show m+1+j+1=m+1+(j+1) by omega,ih hb,action_letter]
    | zero => simp [comm_apply]
    | add x y _ _ hx hy =>
      rw [map_add,LinearMap.add_apply,Pi.add_apply,hx,hy,Dynkin.comm_add,LinearMap.add_apply]
    | smul c x _ hx =>
      rw [map_smul,LinearMap.smul_apply,Pi.smul_apply,hx,Dynkin.comm_smul,LinearMap.smul_apply]

def operate (n : ℕ) (z y : Alg K) : Alg K := action K z (fun _ => y) n

theorem operate_one (n : ℕ) (y : Alg K) : operate n 1 y = y := by
  rw [operate,map_one]
  rfl

theorem operate_mul {z : Alg K} {m : ℕ} (hz : z ∈ layers K m) (u y : Alg K) (d : ℕ) :
    operate (m+1+d) (z*u) y = comm ((m+1)*d) z (operate d u y) := by
  rw [operate,map_mul,mul_apply_eq_comp,action_layer hz]
  rfl

theorem comm_closed {z y : Alg K} {m j : ℕ} (hz : z ∈ layers K m) (hy : y ∈ layers K j) :
    comm ((m+1)*(j+1)) z y ∈ layers K (m+1+j) := by
  induction m generalizing z y j with
  | zero =>
    obtain ⟨v,rfl⟩ := hz
    rw [Nat.zero_add,one_mul,Nat.add_comm]
    exact comm_layer _ _ hy
  | succ m ih =>
    rw [layers_succ] at hz
    induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨v,b,hb,rfl⟩ := h
      rw [Dynkin.signed_jacobi,show m+1+1+j=m+1+j+1 by omega,
        show m+1+(j+1)=m+1+j+1 by omega]
      apply Submodule.sub_mem
      · exact comm_layer (m+1+j) v (ih hb hy)
      · rw [show m+1+j+1=m+1+(j+1) by omega]
        exact Submodule.smul_mem _ _ (ih hb (comm_layer j v hy))
    | zero => simp [comm_apply]
    | add x y _ _ hx hy =>
      rw [Dynkin.comm_add,LinearMap.add_apply]
      exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      rw [Dynkin.comm_smul,LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ hx

end ATQ.Representation
