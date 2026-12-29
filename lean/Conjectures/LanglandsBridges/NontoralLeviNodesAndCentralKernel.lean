import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Conjectures.LanglandsBridges.PrimitivePairTwistedCentralizer

private theorem leviThree : (2 : ZMod 3) * 2 = 1 := by decide
private theorem leviTwo : (2 : ZMod 2) = 0 := by decide

private theorem leviCount {α : Type} [Fintype α] [Nontrivial α] {n : ℕ} [Fact n.Prime]
    (σ : Equiv.Perm α) (hs : σ ^ n = 1)
    (hf : ∀ f : α → ℚ, ((∑ j, f j) = 0 → (∀ j, f (σ j) = f j) → f = 0)) :
    Fintype.card α = n := by
  classical
  have trans (x y : α) : σ.SameCycle x y := by
    by_contra hxy
    let g (j : α) := if σ.SameCycle x j then (1:ℚ) else 0
    let f (j : α) := (Fintype.card α : ℚ) * g j - ∑ i, g i
    have hzero : f = 0 := by
      apply hf
      · unfold f
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, sub_self]
      · intro j
        simp only [f, g, Equiv.Perm.sameCycle_apply_right]
    have h : f x = f y := by rw [hzero]; rfl
    have gx : g x = 1 := ite_eq_left Equiv.Perm.SameCycle.rfl
    have gy : g y = 0 := ite_eq_right hxy
    unfold f at h
    rw [gx, gy, mul_one, mul_zero, sub_left_inj] at h
    exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') h
  have hmove (x : α) : σ x ≠ x := by
    obtain ⟨y, hy⟩ := exists_ne x
    exact fun h => hy ((trans x y).eq_of_left h).symm
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  have hc : σ.IsCycle := ⟨x, hmove x, fun y _ => trans x y⟩
  have hall : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun y => Equiv.Perm.mem_support.mpr (hmove y)
  have horder := hc.orderOf
  rw [hall, Finset.card_univ] at horder
  exact horder.symm.trans (orderOf_eq_prime hs hc.ne_one)

set_option maxHeartbeats 800000 in
private theorem leviNodes (n d : ℕ) [Fact n.Prime]
    (hnd : (n = 3 ∧ d = 6) ∨ (n = 2 ∧ d = 7)) : (by
  classical
  exact
      let I := Fin d
      let edge := fun i j : I =>
        (min i.val j.val, max i.val j.val) ∈
          ({(0,1), (0,2), (2,3), (0,4), (4,5), (5,6)} : Finset (ℕ × ℕ))
      let B := ZMod n
      ∀ (S : Finset I) (z : I → B),
        z ≠ 0 →
        (∀ i, 2 * z i = ∑ j : I, if edge i j then z j else 0) →
        (∀ i, (z i ≠ 0 → i ∈ S)) →
        (∀ i ∈ S, ∃ C : Finset I, i ∈ C ∧ C ⊆ S ∧
          (∃ j ∈ C, z j ≠ 0) ∧
          (∀ j ∈ S, (edge i j → j ∈ C)) ∧
          ((∃ j ∈ C, j ≠ i) → ∃ j ∈ C, edge i j) ∧
          C.card + 1 = n) →
        let nodes := Finset.image (fun i : I => i.val) S
        (n = 3 → nodes = {2,3,4,5} ∧ d - S.card = 2) ∧
        (n = 2 → nodes = {1,4,6} ∧ d - S.card = 4)) := by
  classical
  rcases hnd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · intro I edge B S z hz he hsup hcomp nodes
    have e0 : 2 * z 0 = z 1 + (z 2 + z 4) := by
      have h := he 0
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 0) = ({1,2,4} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_insert (show (1 : I) ∉ ({2,4} : Finset I) by unfold I; decide),
        Finset.sum_insert (show (2 : I) ∉ ({4} : Finset I) by unfold I; decide),
        Finset.sum_singleton] at h
      exact h
    have e1 : 2 * z 1 = z 0 := by
      have h := he 1
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 1) = ({0} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_singleton] at h
      exact h
    have e2 : 2 * z 2 = z 0 + z 3 := by
      have h := he 2
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 2) = ({0,3} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_insert (show (0 : I) ∉ ({3} : Finset I) by unfold I; decide),
        Finset.sum_singleton] at h
      exact h
    have e3 : 2 * z 3 = z 2 := by
      have h := he 3
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 3) = ({2} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_singleton] at h
      exact h
    have e5 : 2 * z 5 = z 4 := by
      have h := he 5
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 5) = ({4} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_singleton] at h
      exact h
    have h22 : (2 : B) * 2 = 1 := leviThree
    have cancel (x : B) (h : 2 * x = 0) : x = 0 := by
      have e := congrArg (fun y : B => 2 * y) h
      change 2 * (2 * x) = 2 * 0 at e
      rwa [← mul_assoc, h22, one_mul, mul_zero] at e
    have z0 : z 0 = 0 := by
      rw [← e3, ← mul_assoc, h22, one_mul] at e2
      exact add_right_cancel (e2.symm.trans (zero_add _).symm)
    have z1 : z 1 = 0 := cancel _ (e1.trans z0)
    have e24 : z 2 + z 4 = 0 := by simpa [z0,z1] using e0.symm
    have nz2 : z 2 ≠ 0 := by
      intro z2
      have z4 : z 4 = 0 := by simpa [z2] using e24
      have z3 := cancel _ (e3.trans z2)
      have z5 := cancel _ (e5.trans z4)
      apply hz
      funext i
      fin_cases i
      · exact z0
      · exact z1
      · exact z2
      · exact z3
      · exact z4
      · exact z5
    have nz4 : z 4 ≠ 0 := fun h => nz2 (by simpa [h] using e24)
    have nz3 : z 3 ≠ 0 := fun h => nz2 (by rw [← e3, h, mul_zero])
    have nz5 : z 5 ≠ 0 := fun h => nz4 (by rw [← e5, h, mul_zero])
    have s2 := hsup 2 nz2
    have s3 := hsup 3 nz3
    have s4 := hsup 4 nz4
    have s5 := hsup 5 nz5
    have s0 : (0 : I) ∉ S := by
      intro h0
      obtain ⟨C, hC, _, _, hneigh, _, hcard⟩ := hcomp 0 h0
      have c2 := hneigh 2 s2 (by unfold edge I; decide)
      have c4 := hneigh 4 s4 (by unfold edge I; decide)
      have sub : ({0,2,4} : Finset I) ⊆ C := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hC,c2,c4⟩
      have le := Finset.card_le_card sub
      rw [show ({0,2,4} : Finset I).card = 3 by unfold I; decide] at le
      omega
    have s1 : (1 : I) ∉ S := by
      intro h1
      obtain ⟨C, _, hCS, ⟨j,hj,hzj⟩, _, hadj, _⟩ := hcomp 1 h1
      have hj1 : j ≠ 1 := fun e => hzj (e.symm ▸ z1)
      obtain ⟨k, hk, hek⟩ := hadj ⟨j, hj, hj1⟩
      have unique : ∀ i : I, edge 1 i → i = 0 := by unfold edge I; decide
      exact s0 (unique k hek ▸ hCS hk)
    have hset : S = ({2,3,4,5} : Finset I) := by
      apply Finset.Subset.antisymm
      · intro i hi
        fin_cases i
        · exact False.elim (s0 hi)
        · exact False.elim (s1 hi)
        all_goals unfold I; decide
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨s2,s3,s4,s5⟩
    refine ⟨fun _ => ?_, fun h => by omega⟩
    unfold nodes
    rw [hset]
    unfold I
    decide
  · intro I edge B S z hz he hsup hcomp nodes
    have e0 : 2 * z 0 = z 1 + (z 2 + z 4) := by
      have h := he 0
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 0) = ({1,2,4} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_insert (show (1 : I) ∉ ({2,4} : Finset I) by unfold I; decide),
        Finset.sum_insert (show (2 : I) ∉ ({4} : Finset I) by unfold I; decide),
        Finset.sum_singleton] at h
      exact h
    have e1 : 2 * z 1 = z 0 := by
      have h := he 1
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 1) = ({0} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_singleton] at h
      exact h
    have e2 : 2 * z 2 = z 0 + z 3 := by
      have h := he 2
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 2) = ({0,3} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_insert (show (0 : I) ∉ ({3} : Finset I) by unfold I; decide),
        Finset.sum_singleton] at h
      exact h
    have e3 : 2 * z 3 = z 2 := by
      have h := he 3
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 3) = ({2} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_singleton] at h
      exact h
    have e5 : 2 * z 5 = z 4 + z 6 := by
      have h := he 5
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 5) = ({4,6} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_insert (show (4 : I) ∉ ({6} : Finset I) by unfold I; decide),
        Finset.sum_singleton] at h
      exact h
    have e6 : 2 * z 6 = z 5 := by
      have h := he 6
      rw [← Finset.sum_filter] at h
      have heq : Finset.univ.filter (edge 6) = ({5} : Finset I) := by
        unfold edge I
        decide
      rw [heq,
        Finset.sum_singleton] at h
      exact h
    have h2 : (2 : B) = 0 := leviTwo
    have z0 : z 0 = 0 := by simpa [h2] using e1.symm
    have z2 : z 2 = 0 := by simpa [h2] using e3.symm
    have z3 : z 3 = 0 := by simpa [h2,z0] using e2.symm
    have z5 : z 5 = 0 := by simpa [h2] using e6.symm
    have e14 : z 1 + z 4 = 0 := by simpa [h2,z2] using e0.symm
    have e46 : z 4 + z 6 = 0 := by simpa [h2] using e5.symm
    have nz4 : z 4 ≠ 0 := by
      intro z4
      have z1 : z 1 = 0 := by simpa [z4] using e14
      have z6 : z 6 = 0 := by simpa [z4] using e46
      apply hz
      funext i
      fin_cases i
      · exact z0
      · exact z1
      · exact z2
      · exact z3
      · exact z4
      · exact z5
      · exact z6
    have nz1 : z 1 ≠ 0 := fun h => nz4 (by simpa [h] using e14)
    have nz6 : z 6 ≠ 0 := fun h => nz4 (by simpa [h] using e46)
    have support (i : I) (hi : i ∈ S) : z i ≠ 0 := by
      obtain ⟨C, hc, _, ⟨j,hj,hzj⟩, _, _, hcard⟩ := hcomp i hi
      have hle : C.card ≤ 1 := by omega
      rwa [Finset.card_le_one.mp hle i hc j hj]
    have hset : S = ({1,4,6} : Finset I) := by
      apply Finset.Subset.antisymm
      · intro i hi
        have h := support i hi
        fin_cases i
        · exact False.elim (h z0)
        · unfold I; decide
        · exact False.elim (h z2)
        · exact False.elim (h z3)
        · unfold I; decide
        · exact False.elim (h z5)
        · unfold I; decide
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hsup 1 nz1, hsup 4 nz4, hsup 6 nz6⟩
    refine ⟨fun h => by omega, fun _ => ?_⟩
    unfold nodes
    rw [hset]
    unfold I
    decide

private theorem leviDet {k : Type} [Field k] {m : ℕ}
    (C : Matrix (Fin m) (Fin m) k) (h : C.det ≠ 0) :
    (1 - (Polynomial.X : Polynomial k) • C.map (Polynomial.C : k → Polynomial k)).det.natDegree = m := by
  have hc : C.charpoly.coeff 0 ≠ 0 := by
    intro h0
    apply h
    rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  change C.charpolyRev.natDegree = m
  rw [← Matrix.reverse_charpoly, Polynomial.reverse_natDegree,
    Polynomial.natTrailingDegree_eq_zero.mpr (.inr hc), Nat.sub_zero,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private theorem leviMul {G : Type} [Group G] {n : ℕ} [NeZero n] {x y : G}
    (hc : Commute x y) (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : ∀ a b : ZMod n, x ^ a.val * y ^ b.val = 1 → a = 0 ∧ b = 0) :
    ∃ f : Multiplicative (ZMod n × ZMod n) →* G, Function.Injective f ∧
      ∀ a b : ZMod n, f (Multiplicative.ofAdd (a,b)) = x ^ a.val * y ^ b.val := by
  let f : Multiplicative (ZMod n × ZMod n) →* G :=
    { toFun := fun t => x ^ t.toAdd.1.val * y ^ t.toAdd.2.val
      map_one' := by
        change x ^ (0 : ZMod n).val * y ^ (0 : ZMod n).val = 1
        simp
      map_mul' := by
        intro a b
        change x ^ (a.toAdd.1 + b.toAdd.1).val * y ^ (a.toAdd.2 + b.toAdd.2).val =
          x ^ a.toAdd.1.val * y ^ a.toAdd.2.val * (x ^ b.toAdd.1.val * y ^ b.toAdd.2.val)
        rw [ZMod.val_add, ZMod.val_add, ← pow_eq_pow_mod _ hx, ← pow_eq_pow_mod _ hy,
          pow_add, pow_add]
        exact (hc.pow_pow _ _).mul_mul_mul_comm _ _ }
  refine ⟨f, (injective_iff_map_eq_one f).mpr ?_, fun _ _ => rfl⟩
  intro t ht
  obtain ⟨ha,hb⟩ := h t.toAdd.1 t.toAdd.2 ht
  exact Multiplicative.toAdd.injective (Prod.ext ha hb)

private theorem leviPow {k : Type} [Field k] {n : ℕ}
    (X Y : Module.End k (Fin n → k)) (ζ : k)
    (h : ∀ v, X (Y v) = ζ • Y (X v)) (m : ℕ) :
    (∀ v, (X ^ m) (Y v) = ζ ^ m • Y ((X ^ m) v)) ∧
    (∀ v, X ((Y ^ m) v) = ζ ^ m • (Y ^ m) (X v)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    constructor
    · intro v
      rw [pow_succ' X, mul_apply_eq_comp, ih.1, map_smul, h,
        smul_smul, pow_succ, mul_apply_eq_comp]
    · intro v
      rw [pow_succ' Y, mul_apply_eq_comp, h, ih.2, map_smul,
        smul_smul, pow_succ', mul_apply_eq_comp]

private theorem leviScalar {k : Type} [Field k] {n : ℕ} [NeZero n]
    {X Y : Module.End k (Fin n → k)} {ζ : k}
    (hx : Function.Bijective X) (hy : Function.Bijective Y) (hz : IsPrimitiveRoot ζ n)
    (h : ∀ v, X (Y v) = ζ • Y (X v)) (a b : ZMod n) (c : k)
    (hc : ∀ v, (X ^ a.val) ((Y ^ b.val) v) = c • v) : a = 0 ∧ b = 0 := by
  have swap (F : Module.End k (Fin n → k)) (m : ℕ) (v : Fin n → k) :
      (F^m) (F v) = F ((F^m) v) := by
    change (F^m * F) v = (F * F^m) v
    rw [← pow_succ, ← pow_succ']
  obtain ⟨u, hu⟩ := hx.2.iterate a.val (fun _ => (1 : k))
  obtain ⟨v, hv⟩ := hy.2.iterate b.val u
  have hc1 : c • v = (fun _ => (1 : k)) := by
    rw [← hc, pow_apply_eq_iterate, pow_apply_eq_iterate, hv, hu]
  have elim (j : ZMod n) (he : c • v = ζ ^ j.val • (c • v)) : j = 0 := by
    rw [hc1] at he
    have h0 := congrFun he 0
    change (1 : k) = ζ ^ j.val * 1 at h0
    rw [mul_one] at h0
    apply (ZMod.val_eq_zero j).mp
    by_contra hj
    exact j.val_lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hj)
      ((hz.pow_eq_one_iff_dvd _).mp h0.symm))
  constructor
  · apply elim
    obtain ⟨w, hw⟩ := hy.2 v
    calc
      _ = (X ^ a.val) ((Y ^ b.val) (Y w)) := by rw [hc, hw]
      _ = _ := by rw [swap Y, (leviPow X Y ζ h a.val).1, hc, map_smul, hw]
  · apply elim
    obtain ⟨w, hw⟩ := hx.2 v
    calc
      _ = X ((X ^ a.val) ((Y ^ b.val) w)) := by rw [hc, map_smul, hw]
      _ = _ := by rw [← swap X, (leviPow X Y ζ h b.val).2, map_smul, hc, hw]

private theorem leviBij {H : Type} [Group H] {k : Type} [Field k] {n : ℕ}
    (r : H →* Module.End k (Fin n → k)) (x : H) : Function.Bijective (r x) := by
  have hi (g : H) (v : Fin n → k) : r g⁻¹ (r g v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  refine ⟨(show Function.LeftInverse (r x⁻¹) (r x) from hi x).injective, ?_⟩
  exact fun v => ⟨r x⁻¹ v, by simpa only [inv_inv] using hi x⁻¹ v⟩

private theorem leviXn {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} [NeZero n]
    {X Y : Module.End k (Fin n → k)} {ζ : k}
    (hx : Function.Bijective X) (hy : Function.Bijective Y) (hz : IsPrimitiveRoot ζ n)
    (h : ∀ v, X (Y v) = ζ • Y (X v)) :
    (∃ c : k, ∀ v, (X ^ n) v = c • v) ∧ (∃ c : k, ∀ v, (Y ^ n) v = c • v) := by
  have hc (Z : Module.End k (Fin n → k))
      (h1 : ∀ v, X (Z v) = Z (X v)) (h2 : ∀ v, Z (Y v) = Y (Z v)) :
      ∃ c : k, ∀ v, Z v = c • v := by
    obtain ⟨c, he, _⟩ :=
      Conjectures.LanglandsBridges.PrimitivePairTwistedCentralizer k (Fin n → k) n ζ X Y
        (NeZero.pos n) (by simp) hz hx hy h 0 0 Z (by simpa using h1) (by simpa using h2)
    exact ⟨c, by simpa using he⟩
  have swap (F : Module.End k (Fin n → k)) (v : Fin n → k) :
      F ((F ^ n) v) = (F ^ n) (F v) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ', pow_succ]
  refine ⟨hc _ (swap X) ?_, hc _ ?_ (fun v => (swap Y v).symm)⟩
  · simpa only [hz.pow_eq_one, one_smul] using (leviPow X Y ζ h n).1
  · simpa only [hz.pow_eq_one, one_smul] using (leviPow X Y ζ h n).2

set_option maxHeartbeats 1000000 in
theorem Conjectures.LanglandsBridges.NontoralLeviNodesAndCentralKernel : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      (n d : ℕ) [Fact n.Prime],
      ((n = 3 ∧ d = 6) ∨ (n = 2 ∧ d = 7)) →
      let I := Fin d
      let edge := fun i j : I =>
        (min i.val j.val, max i.val j.val) ∈
          ({(0,1), (0,2), (2,3), (0,4), (4,5), (5,6)} : Finset (ℕ × ℕ))
      let B := ZMod n
      ∀ (S : Finset I) (z : I → B),
        z ≠ 0 →
        (∀ i, 2 * z i = ∑ j : I, if edge i j then z j else 0) →
        (∀ i, (z i ≠ 0 → i ∈ S)) →
        (∀ i ∈ S, ∃ C : Finset I, i ∈ C ∧ C ⊆ S ∧
          (∃ j ∈ C, z j ≠ 0) ∧
          (∀ j ∈ S, (edge i j → j ∈ C)) ∧
          ((∃ j ∈ C, j ≠ i) → ∃ j ∈ C, edge i j) ∧
          ∃ σ : Equiv.Perm (Option ↥C), σ ^ n = 1 ∧
            ∀ f : Option ↥C → ℚ,
              ((∑ j, f j) = 0 → (∀ j, f (σ j) = f j) → f = 0)) →
        let nodes := Finset.image (fun i : I => i.val) S
        (n = 3 → nodes = {2,3,4,5} ∧ d - S.card = 2) ∧
        (n = 2 → nodes = {1,4,6} ∧ d - S.card = 4) ∧
        ∀ (A H G V : Type) [Group A] [Group H] [Group G]
          [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (ρ : A →* G) (τ : H →* A) (act : G →* Module.End k V)
          (x y : H) (ζ : I → k) (R : I → H →* Module.End k (Fin n → k)),
          Module.finrank k V = d - S.card →
          let J := fun g : A => Commute g (τ x) ∧ Commute g (τ y)
          (∀ h : H, J (τ h) ∧ act (ρ (τ h)) = 1) →
          (∀ g : A, (J g → act (ρ g) = 1 → ∃ h : H, ρ g = ρ (τ h))) →
          (∀ h : H, (ρ (τ h) = 1 ↔ (∀ i ∈ S, ∃ c : k,
            ∀ v : Fin n → k, R i h v = c • v))) →
          (∀ i ∈ S, IsPrimitiveRoot (ζ i) n ∧
            ∀ v : Fin n → k, R i x (R i y v) = ζ i • R i y (R i x v)) →
          (∀ h : H, ∃ a b : Fin n, ∀ i ∈ S, ∀ v : Fin n → k,
            R i x (R i h v) = ζ i ^ a.val • R i h (R i x v) ∧
            R i h (R i y v) = ζ i ^ b.val • R i y (R i h v)) →
          Module.finrank k V = (if n = 3 then 2 else 4) ∧
          (∀ C : Matrix (Fin (Module.finrank k V)) (Fin (Module.finrank k V)) k,
            (C.det ≠ 0 →
              (1 - (Polynomial.X : Polynomial k) • C.map (Polynomial.C : k → Polynomial k)).det.natDegree =
                (if n = 3 then 2 else 4))) ∧
          ∃ f : Multiplicative (B × B) →* G, Function.Injective f ∧
            (∀ a b : B, f (Multiplicative.ofAdd (a,b)) =
              ρ (τ x) ^ a.val * ρ (τ y) ^ b.val) ∧
            (∀ g : A, (J g → (act (ρ g) = 1 ↔ ρ g ∈ Set.range f))) ∧
            (∀ g : A, (J g → ∀ u, Commute (ρ g) (f u)))) := by
  classical
  intro k _ _ _ n d _ hnd I edge B S z hz he hsup hcomp nodes
  have hist := leviNodes n d hnd S z hz he hsup (by
    intro i hi
    obtain ⟨C, hiC, hsub, h1, h2, h3, σ, hs, hf⟩ := hcomp i hi
    let _ : Nonempty ↥C := ⟨⟨i, hiC⟩⟩
    refine ⟨C, hiC, hsub, h1, h2, h3, ?_⟩
    simpa only [Fintype.card_option, Fintype.card_coe] using leviCount σ hs hf)
  refine ⟨hist.1, hist.2, ?_⟩
  intro A H G V _ _ _ _ _ _ ρ τ act x y ζ R hdim J hall hcover hker hxy hweights
  have hrank : Module.finrank k V = if n = 3 then 2 else 4 := by
    rw [hdim]
    rcases hnd with h3 | h2
    · exact ((hist.1 h3.1).2).trans (ite_eq_left h3.1).symm
    · rw [(hist.2 h2.1).2, ite_eq_right (by omega)]
  refine ⟨hrank, fun C h => (leviDet C h).trans hrank, ?_⟩
  have powers (i) (hi : i ∈ S) := leviXn (leviBij (R i) x)
    (leviBij (R i) y) (hxy i hi).1 (hxy i hi).2
  have hx : ρ (τ x) ^ n = 1 := by
    rw [← map_pow, ← map_pow, hker]
    intro i hi
    rw [map_pow]
    exact (powers i hi).1
  have hy : ρ (τ y) ^ n = 1 := by
    rw [← map_pow, ← map_pow, hker]
    intro i hi
    rw [map_pow]
    exact (powers i hi).2
  have hc : Commute (ρ (τ x)) (ρ (τ y)) := (hall x).1.2.map ρ
  have hfree (a b : ZMod n) (h : ρ (τ x) ^ a.val * ρ (τ y) ^ b.val = 1) :
      a = 0 ∧ b = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have hs := hsup i hi
    have hk : ρ (τ (x ^ a.val * y ^ b.val)) = 1 := by simpa using h
    obtain ⟨c, hc⟩ := (hker _).mp hk i hs
    exact leviScalar (leviBij (R i) x) (leviBij (R i) y) (hxy i hs).1 (hxy i hs).2 a b c
      (by simpa only [map_mul, map_pow, mul_apply_eq_comp] using hc)
  obtain ⟨f, hf, hval⟩ := leviMul hc hx hy hfree
  have formula (w : Multiplicative (ZMod n × ZMod n)) :
      f w = ρ (τ x) ^ w.toAdd.1.val * ρ (τ y) ^ w.toAdd.2.val :=
    hval w.toAdd.1 w.toAdd.2
  refine ⟨f, hf, hval, ?_, ?_⟩
  · intro g hg
    constructor
    · intro ht
      obtain ⟨u, hu⟩ := hcover g hg ht
      obtain ⟨a, b, hw⟩ := hweights u
      let p := x ^ b.val * y ^ a.val
      have heq : ρ (τ u) = ρ (τ p) := by
        apply mul_inv_eq_one.mp
        rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, hker]
        intro i hi
        obtain ⟨c, hrep, _⟩ :=
          Conjectures.LanglandsBridges.PrimitivePairTwistedCentralizer k (Fin n → k) n
            (ζ i) (R i x) (R i y) (NeZero.pos n) (by simp) (hxy i hi).1
            (leviBij (R i) x) (leviBij (R i) y) (hxy i hi).2 a.val b.val (R i u)
            (fun v => (hw i hi v).1) (fun v => (hw i hi v).2)
        refine ⟨c, fun v => ?_⟩
        have he' : R i u (R i p⁻¹ v) = c • R i p (R i p⁻¹ v) := by
          simpa only [p, map_mul, map_pow, mul_apply_eq_comp] using hrep (R i p⁻¹ v)
        rw [map_mul, mul_apply_eq_comp, he', ← mul_apply_eq_comp, ← map_mul,
          mul_inv_cancel, map_one, one_apply_eq_self]
      refine ⟨Multiplicative.ofAdd ((b.val : ZMod n), (a.val : ZMod n)), ?_⟩
      rw [hval, ZMod.val_natCast_of_lt b.isLt, ZMod.val_natCast_of_lt a.isLt, hu, heq]
      simp [p]
    · rintro ⟨w, hw⟩
      rw [← hw, formula,  map_mul, map_pow, map_pow, (hall x).2, (hall y).2]
      simp
  · intro g hg w
    rw [formula]
    exact ((hg.1.map ρ).pow_right _).mul_right ((hg.2.map ρ).pow_right _)
