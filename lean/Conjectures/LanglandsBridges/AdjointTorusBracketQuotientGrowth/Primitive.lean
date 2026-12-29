import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Layers
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Action

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG
namespace ATQ.Dynkin

variable {K : Type} [Field K]

private theorem parity_left (m j : ℕ) :
    (-1 : K)^((m+1)*(j+0)) = (-1 : K)^(m+1) * (-1 : K)^((m+1)*(j+1)) := by
  rw [← pow_add, show m+1+(m+1)*(j+1) = (m+1)*(j+0)+(m+1)*2 by ring,pow_add,pow_mul]
  simp

private theorem parity_right (m j : ℕ) :
    (-1 : K)^(m+1) * (-1 : K)^((0+1)*(j+m)) = (-1 : K)^((0+1)*(j+1)) := by
  rw [← pow_add, show m+1+(0+1)*(j+m) = (0+1)*(j+1)+m*2 by ring,pow_add,pow_mul]
  simp

private theorem primitive_comm_aux (m j : ℕ) (x y t u v a b : Alg K) :
    ((-1 : K)^((0+1)*(j+1))) •
        (x * (((-1 : K)^((m+1)*(j+1))) • (y*t) + v)) +
      (((-1 : K)^((m+1)*(j+0))) • (y*u) + a) -
      ((-1 : K)^(m+1)) •
        (((-1 : K)^((m+1)*(j+1))) •
           (y * (((-1 : K)^((0+1)*(j+1))) • (x*t) + u)) +
         (((-1 : K)^((0+1)*(j+m))) • (x*v) + b)) =
    ((-1 : K)^((m+1+1)*(j+1))) • (comm (m+1) x y * t) +
      (a - ((-1 : K)^(m+1)) • b) := by
  have he : (-1 : K)^((m+1+1)*(j+1)) =
      (-1 : K)^((0+1)*(j+1)) * (-1 : K)^((m+1)*(j+1)) := by
    rw [← pow_add, show (m+1+1)*(j+1) = (0+1)*(j+1)+(m+1)*(j+1) by ring]
  simp only [comm_apply,alg_sub_mul,smul_mul_assoc,mul_add x,mul_add y,mul_smul_comm,smul_add,smul_sub,
    smul_smul,mul_assoc x,mul_assoc y,parity_left m j,parity_right m j,he]
  rw [mul_comm ((-1:K)^((m+1)*(j+1))) ((-1:K)^((0+1)*(j+1))),
    mul_comm ((-1:K)^(m+1)) (((-1:K)^((0+1)*(j+1))) * ((-1:K)^((m+1)*(j+1))))]
  abel

set_option maxHeartbeats 2000000 in
theorem primitive_comm {m : ℕ} {x y : Alg K} (hx : primitive 0 x) (hy : primitive m y) :
    primitive (m+1) (comm (m+1) x y) := by
  intro s
  have ha : action K (comm (m+1) x y) s =
      action K x (action K y s) + -((-1:K)^(m+1)) • action K y (action K x s) := by
    have hh : comm (m+1) x y = x*y + -((-1:K)^(m+1)) • (y*x) := by
      rw [comm_apply,alg_neg_smul,sub_eq_add_neg]
    rw [hh,map_add,map_smul,map_mul,map_mul,LinearMap.add_apply,LinearMap.smul_apply]
    rfl
  rw [ha]
  constructor
  · rw [Prod.fst_add, Prod.smul_fst, alg_neg_smul, ← sub_eq_add_neg, (hx _).1,(hy _).1,(hy _).1,(hx _).1,comm_apply,
      alg_sub_mul,smul_mul_assoc,mul_assoc,mul_assoc]
  intro j p
  rw [Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,alg_neg_smul,←sub_eq_add_neg,(hx _).2,(hy _).2,(hy _).2,(hx _).2,off_action hy,off_action hx,
    ← mixed_comm]
  exact primitive_comm_aux m j _ _ _ _ _ _ _

theorem primitive_layer (m : ℕ) {x : Alg K} (hx : x ∈ layers K m) : primitive m x := by
  induction m generalizing x with
  | zero =>
    obtain ⟨v,rfl⟩ := hx
    exact primitive_letter v
  | succ m ih =>
    rw [layers_succ] at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨v,y,hy,rfl⟩ := h
      exact primitive_comm (primitive_letter v) (ih hy)
    | zero => exact primitive_zero _
    | add _ _ _ _ hx hy => exact primitive_add hx hy
    | smul c _ _ hx => exact primitive_smul hx c

def start (K : Type) [Field K] : DState K := (1,0)

def run (K : Type) [Field K] : Alg K →ₗ[K] DState K where
  toFun z := action K z (start K)
  map_add' _ _ := by rw [map_add,LinearMap.add_apply]
  map_smul' _ _ := by rw [map_smul,LinearMap.smul_apply]; rfl

theorem run_mul (u v : Alg K) : run K (u*v) = action K u (run K v) := by
  change action K (u*v) (start K) = _
  rw [map_mul]
  rfl

def D (j : ℕ) (p : Module.Dual K (Alg K)) : Module.End K (Alg K) where
  toFun x := (run K x).2 j p
  map_add' _ _ := by rw [map_add]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

theorem D_one (j : ℕ) (p : Module.Dual K (Alg K)) : D j p 1 = 0 := by
  change (action K 1 (start K)).2 j p = 0
  rw [map_one]
  rfl

theorem D_mul_succ (v : V8 K) (x : Alg K) (j : ℕ) (p : Module.Dual K (Alg K)) :
    D (j+1) p (letter K v*x) = ((-1:K)^(j+2)) • (letter K v * D (j+1) p x) +
      D j (p.comp (comm (j+1) (letter K v))) x := by
  change (run K (_*_)).2 _ p = _
  rw [run_mul,action_letter,step_succ]
  rfl

theorem run_word [CharZero K] {f : V8 K →ₗ[K] EIC.Space K} (hf : Model K f)
    (w : List Letter) : (run K (valWord hf w)).1 = valWord hf w := by
  induction w with
  | nil =>
    rw [valWord_nil]
    change (action K 1 (start K)).1 = _
    rw [map_one]
    rfl
  | cons i w ih => rw [valWord_cons,run_mul,action_letter,step_fst,ih]

theorem run_fst [CharZero K] {f : V8 K →ₗ[K] EIC.Space K} {hf : Model K f}
    {n : ℕ} {x : Alg K} (hx : x ∈ graded hf n) : (run K x).1 = x := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨w,_,rfl⟩ := h; exact run_word hf w
  | zero => rw [map_zero]; rfl
  | add _ _ _ _ hx hy => rw [map_add,Prod.fst_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,Prod.smul_fst,hx]

theorem D_mul_zero [CharZero K] {f : V8 K →ₗ[K] EIC.Space K} {hf : Model K f}
    {n : ℕ} {x : Alg K} (hx : x ∈ graded hf n)
    (v : V8 K) (p : Module.Dual K (Alg K)) :
    D 0 p (letter K v*x) = -(letter K v*D 0 p x) + p (letter K v) • x := by
  change (run K (_*_)).2 _ p = _
  rw [run_mul,action_letter,step_zero,run_fst hx]
  rfl

theorem D_mul_layer [CharZero K] {f : V8 K →ₗ[K] EIC.Space K} {hf : Model K f}
    {n m : ℕ} {x y : Alg K} (hx : x ∈ graded hf n) (hy : y ∈ layers K m)
    (p : Module.Dual K (Alg K)) :
    D m p (y*x) = ((-1:K)^(m+1)) • (y*D m p x) + (((m+1:ℕ) : K) * p y) • x := by
  have hs : ((-1:K)^((m+1)*(m+1))) = (-1:K)^(m+1) := by
    have he : ∀ n : ℕ, ((-1:K)^(n*n)) = (-1:K)^n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (n+1)*(n+1)=n*n+n*2+1 by ring,pow_succ,pow_add,ih,pow_mul]
        simp [pow_succ]
        rcases neg_one_pow_eq_or K n with he | he <;> simp [he]
    exact he (m+1)
  change (run K (_*_)).2 _ p = _
  rw [run_mul,(primitive_layer _ hy _).2,off,ite_eq_left rfl,run_fst hx,hs]
  rfl

end ATQ.Dynkin
