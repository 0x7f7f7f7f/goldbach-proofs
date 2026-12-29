import Mathlib

/-!
Finite stochastic matrices and twists. The estimates use the contraction
of oscillations by a positive power. Compare Goldbach Proofs,
AdjointCyclicCartanGrowth.TraceLimit by @blhqqqqq, Apache-2.0, commit
30cb9dbf11cc8538702d3a4ceb47b34fe27e4885. We also solve the Poisson equation
modulo constants, without choosing a spectral decomposition.
-/

noncomputable section
open scoped Classical
open Filter Topology
namespace AQ.Walk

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

theorem Mixing.entry (h : Mixing P) (n : ℕ) (i j : J) : (P ^ n) i j ≤ 1 :=
  (Finset.single_le_sum (f := (P ^ n) i) (fun k _ => h.nn_pow n i k)
    (Finset.mem_univ j)).trans_eq (h.rows n i)

theorem Mixing.mean (h : Mixing P) (x : J → ℝ) (i : J) (c : ℝ) :
    (∑ j, P i j * (x j + c)) = P.mulVec x i + c := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h.row, one_mul]
  rfl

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

theorem Mixing.uniform_minor [Nonempty J] (h : Mixing P) :
    ∃ d : ℕ, 0 < d ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i j, δ ≤ (P ^ d) i j := by
  obtain ⟨d, hd, hp⟩ := h.prim
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
    (fun z : J × J => (P ^ d) z.1 z.2) Finset.univ_nonempty
  exact ⟨d, hd, _, hp a.1 a.2, h.entry d _ _, fun i j => ha (i, j) (Finset.mem_univ _)⟩

private theorem oscillation [Nonempty J] (h : Mixing P) {d n : ℕ} {δ ε : ℝ}
    (hd : ∀ i j, δ ≤ (P ^ d) i j)
    (hx : ∀ i j k, (P ^ n) i k - (P ^ n) j k ≤ ε) (i j k : J) :
    (P ^ (d+n)) i k - (P ^ (d+n)) j k ≤ (1 - δ) * ε := by
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ (fun r => (P ^ n) r k)
    Finset.univ_nonempty
  let z := (P ^ n) l k
  have low (r : J) : 0 ≤ (P ^ (d+n)) r k - z :=
    sub_nonneg.mpr <| calc
      z = ∑ a, (P ^ d) r a * z := by rw [← Finset.sum_mul, h.rows, one_mul]
      _ ≤ (P ^ (d+n)) r k := by
        rw [pow_add, Matrix.mul_apply]
        exact Finset.sum_le_sum fun a ha =>
          mul_le_mul_of_nonneg_left (hl a ha) (h.nn_pow _ _ _)
  have high : (P ^ (d+n)) i k - z ≤ (1 - δ) * ε :=
    calc
      _ = ∑ a, ((P ^ d) i a - if a = l then δ else 0) * ((P ^ n) a k - z) := by
        rw [pow_add, Matrix.mul_apply]
        simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, show (P ^ n) l k = z from rfl,
          mul_sub, ← Finset.sum_mul, h.rows, one_mul]
        ring
      _ ≤ ∑ a, ((P ^ d) i a - if a = l then δ else 0) * ε := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hx a l k) ?_
        split
        · exact sub_nonneg.mpr (hd _ _)
        · simpa using h.nn_pow d i a
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_sub_distrib, h.rows]; simp
  linarith only [high, low j]

theorem Mixing.small [Nonempty J] (h : Mixing P) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ i j k, |(P ^ m) i k - (P ^ m) j k| < ε := by
  obtain ⟨d, _, δ, hd, hd1, hl⟩ := h.uniform_minor
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hd1)
    (sub_lt_self (1 : ℝ) hd)
  obtain ⟨n, hn⟩ := (hpow.eventually (gt_mem_nhds he)).exists
  have hh (r : ℕ) : ∀ i j k, (P ^ (r*d)) i k - (P ^ (r*d)) j k ≤ (1 - δ) ^ r := by
    induction r with
    | zero =>
      intro i j k
      rw [pow_zero]
      exact (sub_le_self _ (h.nn_pow _ _ _)).trans (h.entry _ _ _)
    | succ r ih =>
      rw [Nat.succ_mul, Nat.add_comm, pow_succ']
      exact oscillation h hl ih
  refine ⟨n*d, fun i j k => lt_of_le_of_lt ?_ hn⟩
  exact abs_sub_le_iff.mpr ⟨hh n i j k, hh n j i k⟩

end AQ.Walk
