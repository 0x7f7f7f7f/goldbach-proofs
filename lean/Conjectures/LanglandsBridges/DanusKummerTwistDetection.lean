import Mathlib
open Polynomial

theorem Conjectures.LanglandsBridges.DanusKummerTwistDetection : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup V]
      [Module k V] (A : Module.End k V) (d : ℕ),
      0 < d → A^d = 1 →
      (∀ a : k, a^d = 1 → ∀ v, A v = a • v → v = 0) →
      ∀ v : V, v = 0) := by
  intro k V _ _ _ _ _ A d hd hA he v
  let p : Polynomial k := X ^ d - 1
  have hm : p.Monic := monic_X_pow_sub_one hd.ne'
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
  have aux (s : Multiset k) (hs : ∀ a ∈ s, a^d = 1)
      (h : (aeval A (s.map (fun a => X - C a)).prod) v = 0) : v = 0 := by
    induction s using Multiset.induction_on with
    | empty => simpa using h
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C,
        mul_apply_eq_comp, LinearMap.sub_apply, Module.algebraMap_end_apply] at h
      exact ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
        (he a (hs a (Multiset.mem_cons_self _ _)) _ (sub_eq_zero.mp h))
  refine aux p.roots ?_ ?_
  · intro a ha
    have h := (mem_roots hm.ne_zero).mp ha
    simpa [p, Polynomial.IsRoot, sub_eq_zero] using h
  · rw [← hsplit]
    simp [p, hA]
