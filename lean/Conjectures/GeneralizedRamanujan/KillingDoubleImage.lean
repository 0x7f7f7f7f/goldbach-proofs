import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

namespace TraceN

theorem dnil (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (N Y : Module.End ℂ V) (hn : IsNilpotent N)
    (h : N * (N * Y - Y * N) = (N * Y - Y * N) * N) :
    IsNilpotent (N * Y - Y * N) := by
  let D := N * Y - Y * N
  let δ := LinearMap.mulLeft ℂ N - LinearMap.mulRight ℂ N
  have hd : N * D = D * N := h
  have step (Z : Module.End ℂ V) : δ (Z * Y) = δ Z * Y + Z * D := by
    change N * (Z * Y) - Z * Y * N = (N * Z - Z * N) * Y + Z * (N * Y - Y * N)
    noncomm_ring
  have flat (Z : Module.End ℂ V) : δ (Z * D) = δ Z * D := by
    change N * (Z * D) - Z * D * N = (N * Z - Z * N) * D
    rw [sub_mul, mul_assoc Z N D, hd, mul_assoc Z D N, mul_assoc N Z D]
  have leib (k : ℕ) (Z : Module.End ℂ V) :
      (δ ^ (k+1)) (Z * Y) = (δ ^ (k+1)) Z * Y + (k+1) • ((δ ^ k) Z * D) := by
    induction k with
    | zero => simp [step]
    | succ k ih =>
      rw [pow_succ' δ (k+1), mul_apply_eq_comp, ih, δ.map_add, map_nsmul,
        step, flat, mul_apply_eq_comp, add_assoc, add_comm (_ * D),
        pow_succ' δ k]
      simp only [mul_apply_eq_comp, succ_nsmul]
  have diag (k : ℕ) :
      (δ ^ k) (Y ^ k) = k.factorial • (D^k) ∧ (δ ^ (k+1)) (Y^k) = 0 := by
    induction k with
    | zero =>
      constructor
      · simp
      · rw [pow_one, pow_zero]
        change N * 1 - 1 * N = 0
        simp
    | succ k ih =>
      constructor
      · rw [pow_succ Y, leib, ih.2, ih.1, zero_mul, zero_add, smul_mul_assoc,
          ← pow_succ, ← mul_smul, Nat.factorial_succ]
      · rw [pow_succ Y, leib (k+1), pow_succ' δ (k+1), mul_apply_eq_comp,
          ih.2, δ.map_zero, zero_mul, zero_mul, smul_zero, add_zero]
  obtain ⟨k,hk⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) hn
  rw [LieAlgebra.ad_eq_lmul_left_sub_lmul_right] at hk
  change δ ^ k = 0 at hk
  have he := (diag k).1.symm
  rw [hk, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul ℂ] at he
  exact ⟨k,(smul_eq_zero.mp he).resolve_left
    (by exact_mod_cast (Nat.factorial_pos k).ne')⟩

end TraceN


namespace TraceN

theorem stepNil {R : Type} [Ring R] (N Y C : R) (hc : Y*N = C + N*Y)
    (h : C*N = N*C) (hn : IsNilpotent N) (hd : IsNilpotent C) :
    IsNilpotent (N*Y) := by
  have st (k : ℕ) : N*Y*N^k = N^k*(k • C) + N^(k+1)*Y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ N k, ← mul_assoc, ih, add_mul, mul_assoc, smul_mul_assoc, h,
        mul_assoc (N^(k+1)) Y, hc, add_smul, one_smul, pow_succ N (k+1), pow_succ N k]
      simp only [mul_add, mul_assoc, mul_smul_comm, add_assoc]
  have pp (k a : ℕ) : ∃ Z : R, (N*Y)^a * N^k = N^k * (k • C)^a + N^(k+1)*Z := by
    induction a with
    | zero => exact ⟨0,by simp⟩
    | succ a ih =>
      obtain ⟨Z,hZ⟩ := ih
      refine ⟨Y*(k • C)^a + (((k+1) • C) * Z + N*Y*Z),?_⟩
      rw [pow_succ' (N*Y), mul_assoc, hZ, mul_add, ← mul_assoc, st k,
        ← mul_assoc (N*Y), st (k+1), pow_succ' (k • C),pow_succ N (k+1)]
      simp only [add_mul, mul_add, mul_assoc,add_assoc]
  have lift (k : ℕ) : ∃ (a : ℕ) (Z : R), (N*Y)^a = N^k*Z := by
    induction k with
    | zero => exact ⟨0,1,by simp⟩
    | succ k ih =>
      obtain ⟨a,Z,hZ⟩ := ih
      obtain ⟨b,hb⟩ := hd.smul k
      obtain ⟨U,hU⟩ := pp k b
      exact ⟨b+a,U*Z,by rw [pow_add,hZ,← mul_assoc,hU,hb,mul_zero,zero_add,mul_assoc]⟩
  obtain ⟨k,hk⟩ := hn
  obtain ⟨a,Z,ha⟩ := lift k
  exact ⟨a,by rw [ha,hk,zero_mul]⟩

end TraceN
/- EDGE volume II, V5, line 106. The double commutator condition
forces the single commutator to be nilpotent by iterating the inner
derivation. On successive powers of N, NY acts by its scalar multiples.
Lifting these divisibilities gives nilpotence before taking the trace. -/

private theorem localDoubleTrace : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (N Y : Module.End ℂ V), IsNilpotent N → N * (N * Y - Y * N) = (N * Y - Y * N) * N → LinearMap.trace ℂ V (N * Y) = 0) := by
  intro V _ _ _ N Y hn h
  have hd := TraceN.dnil V N Y hn h
  have hh : IsNilpotent (N*Y) := TraceN.stepNil N Y (-(N*Y-Y*N))
    (by abel) (by rw [neg_mul, mul_neg, h]) hn hd.neg
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hh).eq_zero

/- EDGE volume II, V5, line 106.
   This step produces a weight-two element in the image of ad e.
   It does not require or assert that its adjoint is semisimple. -/

namespace WeightTwo
open LieAlgebra


theorem twice_range (tr : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (N Y : Module.End ℂ V), IsNilpotent N →
      N * (N * Y - Y * N) = (N * Y - Y * N) * N → LinearMap.trace ℂ V (N * Y) = 0)
    (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (hk : (killingForm ℂ L).Nondegenerate) (e : L) (hn : IsNilpotent (ad ℂ L e)) :
    ∃ z : L, ⁅e, ⁅e, z⁆⁆ = e := by
  let T := (ad ℂ L e).comp (ad ℂ L e)
  have ht (x y : L) : killingForm ℂ L (T x) y = killingForm ℂ L x (T y) := by
    change LieModule.traceForm ℂ L L ⁅e, ⁅e,x⁆⁆ y =
      LieModule.traceForm ℂ L L x ⁅e, ⁅e,y⁆⁆
    rw [LieModule.traceForm_apply_lie_apply', LieModule.traceForm_apply_lie_apply', neg_neg]
  have he : e ∈ LinearMap.range T := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hk
      (LieModule.traceForm_isSymm ℂ L L).isRefl (LinearMap.range T)]
    intro y hy
    have hty : T y = 0 := hk.2 _ fun x => by
      rw [← ht]
      exact hy (T x) (LinearMap.mem_range_self T x)
    change ⁅e, ⁅e, y⁆⁆ = 0 at hty
    rw [LieModule.traceForm_comm ℂ L L y e]
    apply tr L (ad ℂ L e) (ad ℂ L y) hn
    have hy' := congrArg (ad ℂ L) hty
    have bracket (v w : L) : ad ℂ L ⁅v,w⁆ =
        ad ℂ L v * ad ℂ L w - ad ℂ L w * ad ℂ L v := by
      apply LinearMap.ext
      intro z
      exact lie_lie v w z
    rw [bracket, bracket, map_zero] at hy'
    exact sub_eq_zero.mp hy'
  exact he


end WeightTwo

theorem Conjectures.GeneralizedRamanujan.KillingDoubleImage : (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] [LieAlgebra.IsKilling ℂ L] (e : L), IsNilpotent (LieAlgebra.ad ℂ L e) → ∃ x : L, ⁅e, ⁅e, x⁆⁆ = (-2 : ℂ) • e) := by
  intro L _ _ _ _ e hn
  obtain ⟨z,hz⟩ := WeightTwo.twice_range localDoubleTrace L
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ L) e hn
  refine ⟨(-2 : ℂ) • z, ?_⟩
  rw [lie_smul, lie_smul, hz]
