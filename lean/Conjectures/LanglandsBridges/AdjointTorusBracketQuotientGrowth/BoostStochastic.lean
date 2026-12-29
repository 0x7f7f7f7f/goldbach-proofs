import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Tilt

/-!
The finite Poisson equation, shared with our proof of Theorem 37.4. The estimates use the contraction
of oscillations by a positive power. Compare Goldbach Proofs,
AdjointCyclicCartanGrowth.TraceLimit by @blhqqqqq, Apache-2.0, commit
30cb9dbf11cc8538702d3a4ceb47b34fe27e4885. We also solve the Poisson equation
modulo constants, without choosing a spectral decomposition.
-/

noncomputable section
open scoped Classical
open Filter Topology
namespace ATQ.Boost

variable {J : Type} [Fintype J] [DecidableEq J]

structure Mixing (P : Matrix J J ℝ) : Prop where
  nn : ∀ i j, 0 ≤ P i j
  rows : ∀ n : ℕ, ∀ i, ∑ j, (P ^ n) i j = 1
  prim : ∃ d : ℕ, 0 < d ∧ ∀ i j, 0 < (P ^ d) i j

variable {P : Matrix J J ℝ}

theorem Mixing.nn_pow (h : Mixing P) (n : ℕ) (i j : J) : 0 ≤ (P ^ n) i j :=
  Matrix.pow_apply_nonneg h.nn n i j

theorem Mixing.row (h : Mixing P) (i : J) : ∑ j, P i j = 1 := by
  simpa only [pow_one] using h.rows 1 i

theorem Mixing.harmonic [Nonempty J] (h : Mixing P)
    (x : J → ℝ) (hx : P.mulVec x = x) (a b : J) : x a = x b := by
  obtain ⟨d, _, hd⟩ := h.prim
  have hpow (n : ℕ) : (P ^ n).mulVec x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hx, ih]
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have he (i : J) : x i = x m := by
    refine (hm i (Finset.mem_univ _)).eq_or_lt.resolve_right fun hi => ?_
    have ht : (P ^ d).mulVec x m < ∑ j, (P ^ d) m j * x m :=
      Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (hd _ _).le)
        ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hd _ _)⟩
    rw [hpow, ← Finset.sum_mul, h.rows, one_mul] at ht
    exact (lt_irrefl _ ht)
  exact (he a).trans (he b).symm

theorem Mixing.poisson [Nonempty J] (h : Mixing P) (v : J → ℝ) :
    ∃ (x : J → ℝ) (c : ℝ), ∀ i, P.mulVec x i + v i = x i + c := by
  let a := Classical.arbitrary J
  let T : (J → ℝ) →ₗ[ℝ] (J → ℝ) :=
    { toFun := fun x i => x i - P.mulVec x i + x a
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply, Matrix.mulVec_add]
        abel
      map_smul' := by
        intro r x
        funext i
        simp only [Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' (i : J) : x i - P.mulVec x i + x a = 0 := congrFun hx i
    obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
    obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    have hu : P.mulVec x m ≤ x m :=
      calc
        _ ≤ ∑ j, P m j * x m :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hm j hj) (h.nn _ _)
        _ = x m := by rw [← Finset.sum_mul, h.row, one_mul]
    have hv : x l ≤ P.mulVec x l :=
      calc
        _ = ∑ j, P l j * x l := by rw [← Finset.sum_mul, h.row, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hl j hj) (h.nn _ _)
    have hz : x a = 0 := by linarith only [hx' m, hx' l, hu, hv]
    have hfix : P.mulVec x = x := by
      funext i
      linarith only [hz, hx' i]
    exact funext fun i => (h.harmonic x hfix i a).trans hz
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj v
  refine ⟨x, x a, fun i => ?_⟩
  have he : x i - P.mulVec x i + x a = v i := congrFun hx i
  linarith only [he]


open ACG EIC

abbrev Node := ↥ACG.core

def toral (a : I) : Node :=
  ⟨.inr a, mem_core.mpr (by change (0 : ℤ).natAbs ≤ 23; decide)⟩

local instance instNode : Nonempty Node := ⟨toral 0⟩

def graph : Matrix Node Node ℝ := matN Std core

theorem rad_pos : 0 < R :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40) (rate_positive_eigen growth_data).1

def u : Node → ℝ := (rate_positive_eigen growth_data).2.choose

theorem u_pos : ∀ i, 0 < u i := (rate_positive_eigen growth_data).2.choose_spec.1

theorem u_eq : graph.mulVec u = R • u := (rate_positive_eigen growth_data).2.choose_spec.2

def flow := normMat graph R u

theorem stochastic : Mixing flow := by
  refine ⟨?_, normMat_rows graph rad_pos u_pos u_eq, ?_⟩
  · simpa only [pow_one, flow] using normMat_nonneg graph (mat_nonneg Std core) rad_pos u_pos 1
  obtain ⟨d, hd, h⟩ := mat_primitive growth_data
  exact ⟨d, hd, normMat_pos graph h rad_pos u_pos⟩


end ATQ.Boost
