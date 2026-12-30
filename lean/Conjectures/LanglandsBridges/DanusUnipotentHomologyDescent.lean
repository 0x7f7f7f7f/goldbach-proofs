import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusUnipotentHomologyDescent : (by
  classical
  exact
    ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V]
      (d T : Module.End k V) (n : ℕ), d * d = 0 → d * T = T * d →
      (T - 1)^n = 0 →
      let Z := LinearMap.ker d
      let B := (LinearMap.range d).comap Z.subtype
      let q := B.mkQ
      ∃! U : Module.End k (Z ⧸ B), (U - 1)^n = 0 ∧ IsUnit U ∧
        ∀ x y : Z, (y : V) = T x → U (q x) = q y) := by
  intro k _ V _ _ d T n _ hc hn Z B q
  have comm (x : V) : d (T x) = T (d x) := LinearMap.congr_fun hc x
  have stable (x : V) (hx : x ∈ Z) : T x ∈ Z := by
    change d (T x) = 0
    rw [comm, LinearMap.mem_ker.mp hx, map_zero]
  let R : Module.End k Z := T.restrict stable
  have hb : B ≤ B.comap R := by
    intro x hx
    change (x : V) ∈ LinearMap.range d at hx
    change T (x : V) ∈ LinearMap.range d
    obtain ⟨z, hz⟩ := hx
    exact ⟨T z, (comm z).trans (congrArg T hz)⟩
  let U : Module.End k (Z ⧸ B) := B.mapQ B R hb
  have hu (x : Z) : U (q x) = q (R x) := rfl
  have power (x : Z) (m : ℕ) : ∃ y : Z, (y : V) = ((T - 1) ^ m) x.val ∧
      ((U - 1) ^ m) (q x) = q y := by
    induction m with
    | zero => exact ⟨x, by rw [pow_zero] <;> rfl, by rw [pow_zero] <;> rfl⟩
    | succ m ih =>
      obtain ⟨y, hy, he⟩ := ih
      refine ⟨R y - y, ?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, ← hy] <;> rfl
      · rw [pow_succ', Module.End.mul_apply, he]
        change U (q y) - q y = q (R y - y)
        rw [hu, map_sub]
  have hnil : (U - 1) ^ n = 0 := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, hx⟩ := (show Function.Surjective q from B.mkQ_surjective) z
    obtain ⟨y, hy, he⟩ := power x n
    have hz : y = 0 := by
      apply Subtype.ext
      rw [hy, hn] <;> rfl
    rw [← hx, he, hz, map_zero] <;> rfl
  have hunit := (show IsNilpotent (U - 1) from ⟨n, hnil⟩).isUnit_add_one
  rw [sub_add_cancel] at hunit
  refine ⟨U, ⟨hnil, hunit, ?_⟩, ?_⟩
  · intro x y he
    exact (hu x).trans (congrArg q (Subtype.ext he.symm))
  · intro W hw
    apply LinearMap.ext
    intro z
    obtain ⟨x, hx⟩ := (show Function.Surjective q from B.mkQ_surjective) z
    rw [← hx, hu]
    exact hw.2.2 x (R x) rfl
