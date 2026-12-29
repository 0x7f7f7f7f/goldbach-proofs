import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Differential

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG
namespace ATQ.Dynkin

variable {K : Type} [Field K]

/-- The off-diagonal block for a Lie element in degree m+1. -/
def off (m : ℕ) (z : Alg K) (s : DState K) (j : ℕ) (p : Module.Dual K (Alg K)) : Alg K :=
  if m = j then (((m+1 : ℕ) : K) * p z) • s.1 else
  if m < j then s.2 (j-m-1) (p.comp (comm ((m+1)*(j-m)) z)) else 0

def primitive (m : ℕ) (z : Alg K) : Prop :=
  ∀ s : DState K, (action K z s).1 = z * s.1 ∧ ∀ j p,
    (action K z s).2 j p =
      ((-1 : K)^((m+1)*(j+1))) • (z * s.2 j p) + off m z s j p

theorem primitive_letter (v : V8 K) : primitive 0 (letter K v) := by
  intro s
  rw [action_letter]
  refine ⟨rfl, ?_⟩
  intro j p
  cases j with
  | zero => simp [step_zero,off,alg_neg_smul]
  | succ j => simp only [step_succ, off, Nat.zero_ne_add_one, ite_false, Nat.zero_lt_succ,
      ite_true, Nat.sub_zero, Nat.add_sub_cancel, Nat.zero_add, one_mul]

theorem primitive_zero (m : ℕ) : primitive m (0 : Alg K) := by
  intro s
  have h0 (j) : comm j (0 : Alg K) = 0 := by ext x; simp [comm_apply]
  simp [off,h0]

theorem primitive_add {m : ℕ} {u v : Alg K} (hu : primitive m u) (hv : primitive m v) :
    primitive m (u+v) := by
  intro s
  rw [map_add,LinearMap.add_apply]
  refine ⟨?_,?_⟩
  · rw [Prod.fst_add,(hu s).1,(hv s).1,add_mul]
  intro j p
  simp only [Prod.snd_add,Pi.add_apply,LinearMap.add_apply,(hu s).2,(hv s).2,add_mul,
    smul_add,off,comm_add,LinearMap.comp_add,map_add,mul_add,add_smul]
  split_ifs <;> abel

theorem primitive_smul {m : ℕ} {u : Alg K} (hu : primitive m u) (c : K) :
    primitive m (c • u) := by
  intro s
  rw [map_smul, LinearMap.smul_apply]
  refine ⟨?_,?_⟩
  · rw [Prod.smul_fst,(hu s).1,smul_mul_assoc]
  intro j p
  simp only [Prod.smul_snd,Pi.smul_apply,LinearMap.smul_apply,(hu s).2,smul_mul_assoc,
    smul_add,off,comm_smul,LinearMap.comp_smul,map_smul,smul_eq_mul,smul_smul]
  split_ifs <;> simp only [smul_zero, smul_smul, mul_comm c, mul_assoc]

private theorem parity (m j n : ℕ) (h : m ≤ j) :
    (-1 : K)^((n+1)*(j+m)) = (-1 : K)^((n+1)*(j-m)) := by
  rw [show (n+1)*(j+m) = (n+1)*(j-m) + (n+1)*m*2 by
    rw [show j+m = j-m + m*2 by omega, mul_add, mul_assoc],
    pow_add, pow_mul]
  simp

def mixed (m n : ℕ) (z y : Alg K) (s : DState K) (j : ℕ) (p : Module.Dual K (Alg K)) :=
  if m < j then off n y s (j-m-1) (p.comp (comm ((m+1)*(j-m)) z)) else 0

theorem off_action {n : ℕ} {y : Alg K} (hy : primitive n y)
    (m : ℕ) (z : Alg K) (s : DState K) (j : ℕ) (p : Module.Dual K (Alg K)) :
    off m z (action K y s) j p =
      ((-1 : K)^((n+1)*(j+m))) • (y * off m z s j p) + mixed m n z y s j p := by
  rcases lt_trichotomy m j with hm | rfl | hm
  · rw [off,off,ite_eq_right hm.ne,ite_eq_right hm.ne,ite_eq_left hm,ite_eq_left hm,
      mixed,ite_eq_left hm,(hy s).2,parity m j n hm.le,Nat.sub_add_cancel (show 1 ≤ j-m by omega)]
  · simp only [off,mixed,ite_true,lt_self_iff_false,ite_false,(hy s).1,
      parity m m n le_rfl, Nat.sub_self, mul_zero, pow_zero, one_smul, add_zero, mul_smul_comm]
  · simp [off,mixed,hm.ne',hm.not_gt]

theorem skew (m : ℕ) (x y : Alg K) : comm m y x = -((-1 : K)^m) • comm m x y := by
  rw [comm_apply,comm_apply,smul_sub,alg_neg_smul,alg_neg_smul,smul_smul]
  rcases neg_one_pow_eq_or K m with h | h <;>
    simp only [h, neg_mul, one_mul, neg_neg,alg_neg_smul,one_smul] <;> abel

theorem signed_jacobi (d k : ℕ) (x y z : Alg K) :
    comm ((d+1)*k) (comm d x y) z =
      comm (d+k) x (comm (d*k) y z) -
        ((-1 : K)^d) • comm (d*(k+1)) y (comm k x z) := by
  simp only [comm_apply,add_mul,mul_add,one_mul,mul_one,pow_add,alg_mul_sub,alg_sub_mul,
    smul_sub,mul_smul_comm,smul_mul_assoc,mul_assoc,smul_smul]
  rcases neg_one_pow_eq_or K d with hd | hd <;>
    simp only [hd, one_mul, mul_one,neg_mul,mul_neg,neg_neg,alg_neg_smul,one_smul,
      mul_comm ((-1:K)^k)] <;> abel

theorem off_lt {m j : ℕ} (h : m < j) (x : Alg K) (s : DState K) (p : Module.Dual K (Alg K)) :
    off m x s j p = s.2 (j-m-1) (p.comp (comm ((m+1)*(j-m)) x)) := by
  rw [off,ite_eq_right h.ne,ite_eq_left h]

theorem off_gt {m j : ℕ} (h : j < m) (x : Alg K) (s : DState K) (p : Module.Dual K (Alg K)) :
    off m x s j p = 0 := by rw [off,ite_eq_right h.ne',ite_eq_right h.not_gt]

theorem alg_sub_smul (a b : K) (x : Alg K) : (a-b) • x = a • x - b • x := sub_smul a b x

theorem mixed_comm (m : ℕ) (x y : Alg K) (s : DState K) (j : ℕ)
    (p : Module.Dual K (Alg K)) :
    mixed 0 m x y s j p - ((-1 : K)^(m+1)) • mixed m 0 y x s j p =
      off (m+1) (comm (m+1) x y) s j p := by
  rcases lt_trichotomy j (m+1) with h | rfl | h
  · have hj : ¬ m < j := by omega
    rw [mixed,mixed,ite_eq_right hj,smul_zero,sub_zero,off_gt h]
    split
    · next h0 => rw [off_gt (by omega : j-0-1 < m)]
    · rfl
  · simp only [mixed,off, Nat.zero_lt_succ,ite_true,Nat.lt_succ_self,Nat.sub_zero,
      Nat.add_sub_cancel,Nat.add_sub_cancel_left, Nat.zero_add,one_mul,mul_one,Nat.sub_self,
      LinearMap.comp_apply]
    rw [skew (m+1) x y,map_smul,smul_eq_mul,smul_smul,← alg_sub_smul]
    congr 1
    rcases neg_one_pow_eq_or K (m+1) with he | he <;> rw [he] <;> push_cast <;> ring
  · obtain ⟨k,hk⟩ : ∃ k, j = m+1+(k+1) := ⟨j-(m+1)-1,by omega⟩
    have hc : p.comp (comm ((m+2)*(k+1)) (comm (m+1) x y)) =
        (p.comp (comm j x)).comp (comm ((m+1)*(k+1)) y) - ((-1:K)^(m+1)) •
          (p.comp (comm ((m+1)*(k+1+1)) y)).comp (comm (k+1) x) := by
      ext z
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
        signed_jacobi, map_sub, map_smul, hk]
      rfl
    rw [mixed,mixed,ite_eq_left (by omega : 0 < j),ite_eq_left (by omega : m < j),
      off_lt (by omega : m < j-0-1),off_lt (by omega : 0 < j-m-1),off_lt h]
    rw [Nat.sub_zero,Nat.sub_zero,Nat.zero_add,one_mul,one_mul,show j-1-m=k+1 by omega,
      show j-m-1=k+1 by omega,show j-m=k+1+1 by omega,show j-(m+1)=k+1 by omega,
      hc,map_sub,map_smul]

end ATQ.Dynkin
