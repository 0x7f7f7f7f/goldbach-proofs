import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Point

/-! Calculus of vector-valued polynomial functions. Each one uses only a
    finite-dimensional subspace, even when the target is the whole tensor quotient. -/
noncomputable section
open scoped Classical
namespace ABEG.Germ

variable {K G E F Y : Type} [Field K] {A : Subalgebra K (G → K)} {x : G}
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [AddCommGroup Y] [Module K Y]
  {T : Tangent A x}

inductive Velocity (T : Tangent A x) : (G → E) → E → Prop where
  | pure (c : G → K) (hc : c ∈ A) (y : E) : Velocity T (fun t => c t • y) (T.D c • y)
  | add {f g : G → E} {y z : E} (hf : Velocity T f y) (hg : Velocity T g z) :
    Velocity T (fun t => f t + g t) (y+z)

namespace Velocity

variable {f : G → E} {y : E}

theorem const (T : Tangent A x) (v : E) : Velocity T (fun _ => v) 0 := by
  simpa only [one_smul,T.const,zero_smul] using
    (Velocity.pure (T := T) (fun _ => (1:K)) (A.one_mem) v)

theorem eval (h : Velocity T f y) (L : Module.Dual K E) :
    T.D (fun g => L (f g)) = L y := by
  induction h with
  | pure c _ v =>
    have he : (fun g => L (c g • v)) = L v • c := by
      funext g
      rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  | @add f g v w _ _ h k =>
    have he : (fun t => L (f t + g t)) =
        (fun t => L (f t)) + (fun t => L (g t)) := by ext; simp
    rw [he,map_add,h,k,map_add]

theorem unique {z : E} (h : Velocity T f y) (k : Velocity T f z) : y = z := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun p => ?_
  rw [map_sub,← h.eval,← k.eval,sub_self]

theorem mem (h : Velocity T f y) (P : Submodule K E) (hf : ∀ t, f t ∈ P) : y ∈ P := by
  by_contra hn
  obtain ⟨L,hL,h0⟩ := Submodule.exists_le_ker_of_notMem hn
  have he : (fun g => L (f g)) = 0 := funext fun t => h0 (hf t)
  exact hL ((h.eval L).symm.trans (he ▸ map_zero T.D))

theorem map (h : Velocity T f y) (p : E →ₗ[K] F) :
    Velocity T (fun g => p (f g)) (p y) := by
  induction h with
  | pure c hc v =>
    simp only [map_smul]
    exact Velocity.pure c hc _
  | add _ _ h k => simpa only [map_add] using h.add k

theorem smul (h : Velocity T f y) (c : K) : Velocity T (fun g => c • f g) (c • y) :=
  h.map (c • LinearMap.id)

theorem bilinear {g : G → F} {z : F} (p : E →ₗ[K] F →ₗ[K] Y)
    (h : Velocity T f y) (k : Velocity T g z) :
    Velocity T (fun a => p (f a) (g a)) (p y (g x) + p (f x) z) := by
  induction h with
  | pure c hc u =>
    induction k with
    | pure d hd v =>
      have he : (fun a => p (c a • u) (d a • v)) = fun a => (c*d) a • p u v := by
        funext a
        simp only [map_smul,LinearMap.smul_apply,Pi.mul_apply,smul_smul,mul_comm (d a)]
      rw [he]
      convert Velocity.pure (T := T) (c*d) (A.mul_mem hc hd) (p u v) using 1
      simp only [map_smul,LinearMap.smul_apply,smul_smul,T.mul c hc d hd,add_smul]
      rw [add_comm,mul_comm (T.D d)]
    | add _ _ h k =>
      simp only [map_add]
      rw [add_add_add_comm]
      exact h.add k
  | add _ _ h k =>
    simp only [map_add,LinearMap.add_apply]
    rw [add_add_add_comm]
    exact h.add k

theorem sum {ι : Type} (s : Finset ι) (f : ι → G → E) (y : ι → E)
    (h : ∀ i, Velocity T (f i) (y i)) :
    Velocity T (fun g => ∑ i ∈ s, f i g) (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Velocity.const T (0:E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem exists_of_matrix [FiniteDimensional K E] (u : G → E)
    (T : Tangent (functions K u) x) : ∃ y, Velocity T u y := by
  let B := Module.finBasis K E
  let c (i : Fin (Module.finrank K E)) (t : G) := B.coord i (u t)
  have he : (fun t => ∑ i, c i t • B i) = u := funext fun t => B.sum_repr (u t)
  refine ⟨∑ i, T.D (c i) • B i,?_⟩
  have h := Velocity.sum Finset.univ (fun i t => c i t • B i)
    (fun i => T.D (c i) • B i) (fun i => Velocity.pure (T := T) _ (entry u (B.coord i)) _)
  rwa [he] at h

end Velocity

theorem some_velocity [Infinite G] [FiniteDimensional K E] (u : G → E) (hu : Function.Injective u) :
    ∃ (x : G) (T : Tangent (functions K u) x) (y : E), y ≠ 0 ∧ Velocity T u y := by
  obtain ⟨x,T,p,hp⟩ := at_some_matrix (K := K) u hu
  obtain ⟨y,hy⟩ := Velocity.exists_of_matrix u T
  refine ⟨x,T,y,fun he => hp ?_,hy⟩
  rw [hy.eval,he,map_zero]

end ABEG.Germ
