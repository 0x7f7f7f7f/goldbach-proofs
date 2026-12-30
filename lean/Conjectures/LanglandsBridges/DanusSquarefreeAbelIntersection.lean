import Mathlib

open Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.LanglandsBridges.DanusSquarefreeAbelIntersection : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] (x b : I → R) (n : ℕ),
      (∀ i, x i ^ 2 = 0) →
      (∑ i, b i * x i)^n = (n.factorial : R) *
        ∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, b i * x i) := by
  classical
  intro R I _ _ x b n hx
  let y (i : I) := b i * x i
  have pow (i : I) (t : R) (m : ℕ) :
      (y i + t)^(m+1) = t^(m+1) + ↑(m+1 : ℕ) * y i * t^m := by
    have hy : y i ^ 2 = 0 := by simp [y,mul_pow,hx]
    induction m with
    | zero => simp [add_comm]
    | succ m ih =>
      rw [pow_succ _ (m+1),ih]
      push_cast
      linear_combination ((m+1:R) * t^m) * hy
  suffices ∀ S : Finset I, ∀ m : ℕ, (∑ i ∈ S, y i)^m =
      (m.factorial : R) * ∑ s ∈ S.powersetCard m, ∏ i ∈ s, y i from this univ n
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert i S hi ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      have dis : Disjoint (S.powersetCard (m+1)) ((S.powersetCard m).image (insert i)) := by
        rw [disjoint_left]
        intro u hu he
        obtain ⟨s,_,rfl⟩ := mem_image.mp he
        exact hi ((mem_powersetCard.mp hu).1 (mem_insert_self _ _))
      have avoid (s : Finset I) (hs : s ∈ S.powersetCard m) : i ∉ s :=
        fun h => hi ((mem_powersetCard.mp hs).1 h)
      have inj : Set.InjOn (insert i) (S.powersetCard m : Set (Finset I)) := by
        intro s hs u hu he
        simpa only [erase_insert (avoid s hs), erase_insert (avoid u hu)] using
          congrArg (fun v : Finset I => v.erase i) he
      have eq : (∑ s ∈ S.powersetCard m, ∏ a ∈ insert i s, y a) =
          y i * ∑ s ∈ S.powersetCard m, ∏ a ∈ s, y a := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun s hs => prod_insert (avoid s hs)
      rw [sum_insert hi, pow, ih (m+1), ih m, powersetCard_succ_insert hi, sum_union dis,
        sum_image inj, eq, Nat.factorial_succ, Nat.cast_mul]
      ring
