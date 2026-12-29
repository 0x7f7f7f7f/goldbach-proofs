import Mathlib

namespace LIV025

set_option maxHeartbeats 2000000 in
theorem matrixCoeffs {K J : Type} [Fintype K] [Fintype J]
    (C : K → K → K → ℤ) (X : K → Matrix J J ℚ)
    (li : LinearIndependent ℚ X)
    (h : ∀ a b, X a * X b - X b * X a = ∑ c, (C a b c : ℚ) • X c) :
    (∀ a b c, C a b c = -C b a c) ∧
    ∀ a b c d, (∑ e, (C b c e * C a e d + C c a e * C b e d +
      C a b e * C c e d)) = 0 := by
  classical
  have extract (g : K → ℤ) (hg : (∑ i, (g i : ℚ) • X i) = 0) (i : K) : g i = 0 := by
    exact_mod_cast (Fintype.linearIndependent_iff.mp li (fun j => (g j : ℚ)) hg i)
  constructor
  · intro a b c
    apply eq_neg_of_add_eq_zero_left
    apply extract (fun i => C a b i + C b a i) _ c
    simp only [Int.cast_add, add_smul, Finset.sum_add_distrib, ← h]
    abel
  have nest (a b c : K) :
      (∑ d, ((∑ e, C b c e * C a e d : ℤ) : ℚ) • X d) =
      X a * (X b * X c - X c * X b) - (X b * X c - X c * X b) * X a := by
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ← h]
    conv_rhs => rw [h b c, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  intro a b c d
  apply extract (fun i => ∑ e, (C b c e * C a e i + C c a e * C b e i +
    C a b e * C c e i)) _ d
  simp only [Finset.sum_add_distrib, Int.cast_add, add_smul, nest]
  noncomm_ring

theorem rotate {K R : Type} [Fintype K] [AddCommMonoid R] (g : K → K → K → R) :
    (∑ b, ∑ c, ∑ a, g b c a) = ∑ a, ∑ b, ∑ c, g b c a := by
  rw [Finset.sum_comm (f := fun a b => ∑ c, g b c a)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 3000000 in
theorem bracket {K : Type} [Fintype K] (A : K → K → K → ℤ)
    (sk : ∀ a b c, A a b c = -A b a c)
    (jac : ∀ a b c d, (∑ e, (A b c e * A a e d + A c a e * A b e d +
      A a b e * A c e d)) = 0)
    (R : Type) [CommRing R] :
    let L := K → R
    let f := fun (x y : L) (c : K) => ∑ a, ∑ b, x a * y b * (A a b c : R)
    ∃ B : L →ₗ[R] L →ₗ[R] L, (∀ x y, B x y = f x y) ∧
      (∀ x, B x x = 0) ∧ (∀ x y, B x y = -B y x) ∧
      ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0 := by
  classical
  intro L f
  have h1 (x y z : L) : f (x+y) z = f x z + f y z := by
    funext d
    simp only [f, L, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h2 (x y z : L) : f x (y+z) = f x y + f x z := by
    funext d
    simp only [f, L, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  refine ⟨LinearMap.mk₂ R f h1 ?_ h2 ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro t x y
    funext d
    simp only [f, L, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  · intro t x y
    funext d
    simp only [f, L, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm _ t]
  · intro x
    funext d
    change f x x d = 0
    unfold f
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_involution (fun p _ => (p.2,p.1)) ?_ ?_ (by simp) (by simp)
    · rintro ⟨a,b⟩ _
      dsimp
      rw [sk a b d, Int.cast_neg]
      ring
    · rintro ⟨a,b⟩ _ hn he
      have hab : b = a := congrArg Prod.fst he
      subst b
      have hz : A a a d = 0 := by have := sk a a d; omega
      simp [hz] at hn
  · intro x y
    funext d
    change f x y d = -f y x d
    unfold f
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [sk a b d, Int.cast_neg]
    ring
  · intro x y z
    funext d
    change f x (f y z) d + f y (f z x) d + f z (f x y) d = 0
    let g := fun (x y z : L) a b c =>
      ∑ e, x a * y b * z c * ((A b c e : R) * A a e d)
    have expand (u v w : L) : f u (f v w) d = ∑ a, ∑ b, ∑ c, g u v w a b c := by
      unfold f g
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [expand, expand, expand, rotate (g y z x), rotate (g z x y),
      rotate (fun b c a => g z x y c a b)]
    simp only [g, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    have hz := congrArg (fun n : ℤ => (n : R)) (jac a b c d)
    simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_zero] at hz
    have hm := congrArg (fun t => x a * y b * z c * t) hz
    simp only [Finset.mul_sum, mul_zero] at hm
    refine Eq.trans ?_ hm
    refine Finset.sum_congr rfl fun e _ => ?_
    ring

end LIV025

set_option maxHeartbeats 4000000 in
theorem Conjectures.Liuxiv.ChevalleyExtraspecialJacobi : (∀ (I D J M N : Type) [Fintype I] [Fintype D] [Fintype J]
  [DecidableEq D] [LinearOrder I] [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] (P : RootPairing I ℚ M N)
  [P.IsCrystallographic] [P.IsReduced] (ht : M →+ ℚ)
  (ε : I → I → ℤ) (C : I ⊕ D → I ⊕ D → I ⊕ D → ℤ)
  (X : I ⊕ D → Matrix J J ℚ),
  let r : I → I ⊕ D := Sum.inl
  let extra := fun i j k : I => 0 < ht (P.root i) ∧ 0 < ht (P.root j) ∧
    P.root i + P.root j = P.root k ∧
    ∀ a b, 0 < ht (P.root a) → 0 < ht (P.root b) →
      P.root a + P.root b = P.root k → i ≤ a
  (∀ i, ht (P.root i) ≠ 0) →
  LinearIndependent ℚ X →
  (∀ a b, X a * X b - X b * X a = ∑ c, (C a b c : ℚ) • X c) →
  (∀ i j k, P.root i + P.root j = P.root k →
    (ε i j)^2 = 1 ∧ C (r i) (r j) =
      fun c => if c = r k then ε i j * ((P.chainBotCoeff i j : ℤ) + 1) else 0) →
  ∀ σ : I → I → ℤ, (∀ i j k, extra i j k → (σ i j)^2 = 1) →
  ∃ u : I → ℤ, (∀ i, (u i)^2 = 1) ∧
    (∀ i j, P.root i = -P.root j → u i = u j) ∧
    (∀ i j k, extra i j k → u i * u j * u k * ε i j = σ i j) ∧
    let v : I ⊕ D → ℤ := Sum.elim u (fun _ => 1)
    let A := fun a b c => v a * v b * v c * C a b c
    (∀ a b c d, (∑ e, (A b c e * A a e d + A c a e * A b e d +
      A a b e * A c e d)) = 0) ∧
    ∀ (R : Type) [CommRing R],
      let L := (I ⊕ D) → R
      let f := fun (x y : L) (c : I ⊕ D) =>
        ∑ a, ∑ b, x a * y b * (A a b c : R)
      ∃ B : L →ₗ[R] L →ₗ[R] L, (∀ x y, B x y = f x y) ∧
        (∀ x, B x x = 0) ∧ (∀ x y, B x y = -B y x) ∧
        ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0) := by
  classical
  intro I D J M N _ _ _ _ _ _ _ _ _ P _ _ ht ε C X r extra hn li comm coeff σ hs
  let rel := fun i k => ht (P.root i) < ht (P.root k)
  let : IsTrans I rel := ⟨fun _ _ _ h g => lt_trans h g⟩
  let : Std.Irrefl rel := ⟨fun i => lt_irrefl (ht (P.root i))⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl rel
  have smaller {i j k : I} (h : extra i j k) : rel i k ∧ rel j k := by
    unfold rel
    rw [← h.2.2.1, map_add]
    exact ⟨lt_add_of_pos_right _ h.2.1, lt_add_of_pos_left _ h.1⟩
  let E (k : I) := {p : I × I // extra p.1 p.2 k}
  let S := {z : ℤ // z^2 = 1}
  let step (k : I) (prev : ∀ i, rel i k → S) (p : E k) : S :=
    ⟨(prev p.val.1 (smaller p.property).1).val *
      (prev p.val.2 (smaller p.property).2).val * ε p.val.1 p.val.2 * σ p.val.1 p.val.2, by
        have he := (coeff _ _ _ p.property.2.2.1).1
        simp only [mul_pow, (prev p.val.1 (smaller p.property).1).property,
          (prev p.val.2 (smaller p.property).2).property, he, hs _ _ _ p.property, one_mul]⟩
  let F (k : I) (prev : ∀ i, rel i k → S) : S :=
    if h : Nonempty (E k) then step k prev (Classical.choice h) else ⟨1, by decide⟩
  let w : I → S := wf.fix (C := fun _ => S) F
  have recEq (i j k : I) (h : extra i j k) :
      (w k).val = (w i).val * (w j).val * ε i j * σ i j := by
    have ne : Nonempty (E k) := ⟨⟨(i,j),h⟩⟩
    have uniq (p : E k) : p = ⟨(i,j),h⟩ := by
      rcases p with ⟨⟨a,b⟩,g⟩
      change extra a b k at g
      have ha : a = i := le_antisymm (g.2.2.2 i j h.1 h.2.1 h.2.2.1)
        (h.2.2.2 a b g.1 g.2.1 g.2.2.1)
      subst a
      have hb : b = j := P.root.injective (add_left_cancel (g.2.2.1.trans h.2.2.1.symm))
      subst b
      rfl
    change (wf.fix (C := fun _ => S) F k).val = _
    rw [WellFounded.fix_eq]
    unfold F
    rw [dite_eq_left ne, uniq (Classical.choice ne)]
  let pos (i : I) := if 0 < ht (P.root i) then i else P.reflectionPerm i i
  let u (i : I) := (w (pos i)).val
  have usq (i : I) : u i ^ 2 = 1 := (w (pos i)).property
  refine ⟨u, usq, ?_, ?_, ?_⟩
  · intro i j hij
    have hp : pos i = pos j := by
      apply P.root.injective
      unfold pos
      rw [hij, map_neg]
      rcases (hn j).lt_or_gt with hj | hj
      · rw [ite_eq_left (neg_pos.mpr hj), ite_eq_right (not_lt.mpr hj.le), hij,
          P.root_reflectionPerm, P.reflection_apply_self]
      · rw [ite_eq_right (not_lt.mpr (neg_nonpos.mpr hj.le)), ite_eq_left hj,
          P.root_reflectionPerm, P.reflection_apply_self, hij, neg_neg]
    exact congrArg (fun a => (w a).val) hp
  · intro i j k h
    have hk : 0 < ht (P.root k) := lt_trans h.1 (smaller h).1
    simp only [u, pos, ite_eq_left h.1, ite_eq_left h.2.1, ite_eq_left hk, recEq i j k h]
    have hi : (w i).val ^ 2 = 1 := (w i).property
    have hj : (w j).val ^ 2 = 1 := (w j).property
    have he := (coeff i j k h.2.2.1).1
    calc
      _ = (w i).val^2 * (w j).val^2 * (ε i j)^2 * σ i j := by ring
      _ = _ := by rw [hi, hj, he, one_mul, one_mul, one_mul]
  · intro v A
    have vsq (a : I ⊕ D) : v a ^ 2 = 1 := by
      cases a with
      | inl i => exact usq i
      | inr d => exact one_pow _
    obtain ⟨sk,jac⟩ := LIV025.matrixCoeffs C X li comm
    have ask (a b c : I ⊕ D) : A a b c = -A b a c := by
      unfold A
      rw [sk a b c]
      ring
    have pair (a b c d e : I ⊕ D) :
        A b c e * A a e d = v a * v b * v c * v d * (C b c e * C a e d) := by
      unfold A
      calc
        _ = v e ^ 2 * (v a * v b * v c * v d * (C b c e * C a e d)) := by ring
        _ = _ := by rw [vsq, one_mul]
    have aj (a b c d : I ⊕ D) : (∑ e, (A b c e * A a e d + A c a e * A b e d +
        A a b e * A c e d)) = 0 := by
      have hm := congrArg (fun z => v a * v b * v c * v d * z) (jac a b c d)
      simp only [Finset.mul_sum, mul_zero] at hm
      refine Eq.trans ?_ hm
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [pair, pair, pair]
      ring
    exact ⟨aj, LIV025.bracket A ask aj⟩
