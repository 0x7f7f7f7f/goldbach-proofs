import Mathlib

section
namespace WeightedFlag
open MvPolynomial

private def critIdx : Matrix (Fin 3) (Fin 3) (Fin 6) :=
  !![0,1,2; 1,3,4; 2,4,5]

private theorem crit_surj : ∀ t : Fin 6, ∃ i j, critIdx i j = t := by
  intro t
  fin_cases t
  · exact ⟨0,0,rfl⟩
  · exact ⟨0,1,rfl⟩
  · exact ⟨0,2,rfl⟩
  · exact ⟨1,1,rfl⟩
  · exact ⟨1,2,rfl⟩
  · exact ⟨2,2,rfl⟩

private theorem crit_cancel {A : Type} [CommRing A] {a x : A}
    (h : IsUnit a) {I : Ideal A} (hx : a * x ∈ I) : x ∈ I := by
  obtain ⟨u, hu⟩ := h.exists_left_inv
  simpa only [← mul_assoc, hu, one_mul] using I.mul_mem_left u hx

private abbrev CritIx := Fin 50 ⊕ (Fin 6 ⊕ Fin 2)

set_option maxHeartbeats 1500000 in
private theorem crit_matrix (R : Type) [CommRing R] (i j : Fin 3) :
    let M := fun t : Fin 6 => (X (Sum.inr (Sum.inl t)) : MvPolynomial CritIx R)
    let W : Matrix (Fin 3) (Fin 3) (MvPolynomial CritIx R) :=
      !![M 0,M 1,M 2; M 1,M 3,M 4; M 2,M 4,M 5]
    pderiv (Sum.inr (Sum.inl (critIdx i j))) W.det =
      (if i = j then 1 else 2) * W.adjugate i j := by
  intro M W
  rw [Matrix.det_fin_three, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    norm_num [W, M, critIdx, pderiv_mul, Pi.single_apply] <;> ring

set_option maxHeartbeats 1000000 in
theorem critical (R : Type) [CommRing R] (hu : IsUnit (2 : R)) :
      let I := Fin 50 ⊕ (Fin 6 ⊕ Fin 2)
      let A := MvPolynomial I R
      let X : I → A := MvPolynomial.X
      let V := fun i => X (Sum.inl i)
      let M := fun i => X (Sum.inr (Sum.inl i))
      let W : Matrix (Fin 3) (Fin 3) A :=
        !![M 0,M 1,M 2; M 1,M 3,M 4; M 2,M 4,M 5]
      let H := (∑ i, V i ^ 2) + W.det
      let C := Ideal.span (insert H (Set.range (fun i : I => MvPolynomial.pderiv i H)))
      C = Ideal.span (Set.range V ∪ Set.range (fun p : Fin 3 × Fin 3 => W.adjugate p.1 p.2)) := by
  classical
  intro I A X V M W H C
  let D := Ideal.span (Set.range V ∪ Set.range (fun p : Fin 3 × Fin 3 => W.adjugate p.1 p.2))
  have hu' : IsUnit (2 : A) := by
    simpa only [map_ofNat] using hu.map (MvPolynomial.C (σ := I))
  have hV (i : Fin 50) : V i ∈ D := Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  have hW (i j : Fin 3) : W.adjugate i j ∈ D := Ideal.subset_span (Or.inr ⟨(i,j), rfl⟩)
  have hder (i : I) : pderiv i H ∈ C := Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have dV (i : Fin 50) : pderiv (Sum.inl i) H = 2 * V i := by
    simp [H, map_sum, W, Matrix.det_fin_three, M, V, X, Pi.single_apply,
      mul_ite]
  have dS (j : Fin 6 ⊕ Fin 2) : pderiv (Sum.inr j) H = pderiv (Sum.inr j) W.det := by
    simp [H, map_sum, V, X]
  have dM (i j : Fin 3) : pderiv (Sum.inr (Sum.inl (critIdx i j))) H =
      (if i = j then 1 else 2) * W.adjugate i j := by
    rw [dS]
    exact crit_matrix R i j
  have dY (i : Fin 2) : pderiv (Sum.inr (Sum.inr i)) H = 0 := by
    rw [dS]
    simp [W, Matrix.det_fin_three, M, X]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x (rfl | ⟨i,rfl⟩)
    · apply D.add_mem
      · exact D.sum_mem fun i _ => by rw [sq]; exact D.mul_mem_left _ (hV i)
      · rw [Matrix.det_eq_sum_mul_adjugate_row W 0]
        exact D.sum_mem fun i _ => D.mul_mem_left _ (hW i 0)
    · change pderiv i H ∈ D
      rcases i with i | (i | i)
      · rw [dV]
        exact D.mul_mem_left _ (hV i)
      · obtain ⟨i,j,rfl⟩ := crit_surj i
        rw [dM]
        exact D.mul_mem_left _ (hW i j)
      · rw [dY]
        exact D.zero_mem
  · apply Ideal.span_le.mpr
    rintro x (⟨i,rfl⟩ | ⟨⟨i,j⟩,rfl⟩)
    · apply crit_cancel hu'
      rw [← dV]
      exact hder _
    · have hunit : IsUnit (if i = j then (1 : A) else 2) := by
        split
        · exact isUnit_one
        · exact hu'
      apply crit_cancel hunit
      change (if i = j then (1 : A) else 2) * W.adjugate i j ∈ C
      rw [← dM]
      exact hder _

end WeightedFlag
end

section
namespace WeightedFlag
open scoped IsMulCommutative

private theorem giveRoots {Q σ X : Type} [CommRing Q] [Ring X] [Algebra Q X]
    (W : σ → σ → Q) (hs : ∀ i j, W i j = W j i)
    (Z : σ → X) (hz : ∀ i j, Z i * Z j = algebraMap Q X (W i j))
    (hi : Function.Injective (algebraMap Q X)) :
    ∃ (T : Type) (_ : CommRing T) (e : Q →+* T) (z : σ → T),
      Function.Injective e ∧ ∀ i j, z i * z j = e (W i j) := by
  let S := Algebra.adjoin Q (Set.range Z)
  have hS : IsMulCommutative S := Algebra.isMulCommutative_adjoin Q (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    change Z i * Z j = Z j * Z i
    rw [hz, hz, hs i j])
  let f (i : σ) : S := ⟨Z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨S, inferInstance, algebraMap Q S, f, ?_, fun i j => Subtype.ext (hz i j)⟩
  exact fun _ _ e => hi (congrArg Subtype.val e)

/-- A symmetric matrix whose 2 by 2 minors vanish admits a rank-one
    factorization in a faithful commutative ring extension, also over rings
    with zero divisors. The representation acts on scalars and odd vectors. -/
theorem liftRows {Q σ : Type} [CommRing Q] (W : σ → σ → Q)
    (hs : ∀ i j, W i j = W j i)
    (hm : ∀ i j k l, W l j * W i k = W i j * W l k) :
    ∃ (T : Type) (_ : CommRing T) (e : Q →+* T) (z : σ → T),
      Function.Injective e ∧ ∀ i j, z i * z j = e (W i j) := by
  let M := Submodule.span Q (Set.range W)
  let row (i : σ) : M := ⟨W i, Submodule.subset_span ⟨i,rfl⟩⟩
  have rel (v : σ → Q) (hv : v ∈ M) (i j k : σ) : v j * W i k = W i j * v k := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l,rfl⟩ := hx
      exact hm i j k l
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, mul_add, hx, hy]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hx]
      ring
  let N := Q × M
  let Z (i : σ) : Module.End Q N :=
    { toFun := fun x => (x.2.val i, x.1 • row i)
      map_add' := by intro x y; exact Prod.ext rfl (add_smul x.1 y.1 (row i))
      map_smul' := by intro a x; exact Prod.ext rfl (mul_smul a x.1 (row i)) }
  have hz (i j : σ) : Z i * Z j = algebraMap Q (Module.End Q N) (W i j) := by
    apply LinearMap.ext
    intro x
    change ((x.1 • row j).val i, x.2.val j • row i) = (W i j • x.1, W i j • x.2)
    refine Prod.ext ?_ (Subtype.ext (funext fun k => ?_))
    · change x.1 * W j i = W i j * x.1
      rw [hs j i, mul_comm]
    · exact rel x.2.val x.2.property i j k
  apply giveRoots W hs Z hz
  intro x y he
  have hxy := congrArg (fun T : Module.End Q N => (T (1, 0)).1) he
  change x * 1 = y * 1 at hxy
  simpa using hxy

end WeightedFlag
end

section
namespace WeightedFlag

private theorem pair3 (i j : Fin 3) (h : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega

set_option maxHeartbeats 1200000 in
theorem exchange {A Q : Type} [CommRing A] [CommRing Q] (ρ : A →+* Q)
    (W : Matrix (Fin 3) (Fin 3) A) (ha : ∀ i j, ρ (W.adjugate i j) = 0) :
    ∀ i j k l, ρ (W i k) * ρ (W j l) = ρ (W i l) * ρ (W j k) := by
  have sub (i j k l : Fin 3) (h : i < j) (g : k < l) :
      ρ (W i k) * ρ (W j l) = ρ (W i l) * ρ (W j k) := by
    rcases pair3 i j h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
      rcases pair3 k l g with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have h := ha 2 2
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 1 2
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 0 2
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 2 1
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 1 1
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 0 1
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 2 0
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
    · have h := ha 1 0
      simp [Matrix.adjugate_fin_three] at h
      linear_combination -h
    · have h := ha 0 0
      simp [Matrix.adjugate_fin_three] at h
      linear_combination h
  have row (i j k l : Fin 3) (h : i < j) :
      ρ (W i k) * ρ (W j l) = ρ (W i l) * ρ (W j k) := by
    rcases lt_trichotomy k l with g|rfl|g
    · exact sub i j k l h g
    · rfl
    · exact (sub i j l k h g).symm
  intro i j k l
  rcases lt_trichotomy i j with h|rfl|h
  · exact row i j k l h
  · exact mul_comm _ _
  · rw [mul_comm, row j i l k h, mul_comm]

end WeightedFlag
end

section
namespace WeightedFlag
open MvPolynomial

set_option maxHeartbeats 1250000 in
theorem kerVeronese (R : Type) [CommRing R] :
    let I := Fin 50 ⊕ (Fin 6 ⊕ Fin 2)
    let J := Fin 3 ⊕ Fin 2
    let A := MvPolynomial I R
    let B := MvPolynomial J R
    let X : I → A := MvPolynomial.X
    let Y : J → B := MvPolynomial.X
    let V := fun i => X (Sum.inl i)
    let M := fun i => X (Sum.inr (Sum.inl i))
    let W : Matrix (Fin 3) (Fin 3) A :=
      !![M 0,M 1,M 2; M 1,M 3,M 4; M 2,M 4,M 5]
    let Z := fun i => Y (Sum.inl i)
    let F : Fin 6 → B := ![Z 0 ^ 2,Z 0 * Z 1,Z 0 * Z 2,Z 1 ^ 2,Z 1 * Z 2,Z 2 ^ 2]
    let φ : A →ₐ[R] B := MvPolynomial.aeval
      (Sum.elim (fun _ => 0) (Sum.elim F (fun i => Y (Sum.inr i))))
    Ideal.span (Set.range V ∪ Set.range (fun p : Fin 3 × Fin 3 => W.adjugate p.1 p.2)) =
      RingHom.ker φ.toRingHom := by
  classical
  intro I J A B X Y V M W Z F φ
  let L := Ideal.span (Set.range V ∪ Set.range (fun p : Fin 3 × Fin 3 => W.adjugate p.1 p.2))
  have hM (i : Fin 6) : φ (M i) = F i := by simp +zetaDelta
  have hY (i : Fin 2) : φ (X (.inr (.inr i))) = Y (.inr i) := by simp +zetaDelta
  have hw (i j : Fin 3) : φ (W i j) = Z i * Z j := by
    fin_cases i <;> fin_cases j <;> simp [W, hM, F, sq] <;> exact mul_comm _ _
  have hv (i : Fin 50) : φ (V i) = 0 := by simp +zetaDelta
  have hadj (i j : Fin 3) : φ (W.adjugate i j) = 0 := by
    rw [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp [hw] <;> ring
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ (⟨i,rfl⟩|⟨⟨i,j⟩,rfl⟩)
    · exact hv i
    · exact hadj i j
  let ρ := Ideal.Quotient.mk L
  have van (i j : Fin 3) : ρ (W.adjugate i j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨(i,j),rfl⟩))
  have symm (i j : Fin 3) : ρ (W i j) = ρ (W j i) := by
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨T, _, e, z, he, hz⟩ := liftRows (fun i j => ρ (W i j)) symm (by
    intro i j k l
    rw [exchange ρ W van l i j k, mul_comm])
  let g := e.comp ρ
  let y : J → T := Sum.elim z (fun i => g (X (Sum.inr (Sum.inr i))))
  let ψ : B →+* T := eval₂Hom (g.comp MvPolynomial.C) y
  have hz' (i : Fin 3) : ψ (Z i) = z i := by
    unfold Z Y ψ
    rw [eval₂Hom_X']
    rfl
  have hw' (i j : Fin 3) : ψ (φ (W i j)) = g (W i j) := by
    rw [hw, map_mul, hz', hz']
    exact hz i j
  have comp : ψ.comp φ.toRingHom = g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ψ (φ (MvPolynomial.C a)) = _
      unfold φ ψ
      rw [aeval_C, MvPolynomial.algebraMap_eq, eval₂Hom_C]
      rfl
    · intro a
      change ψ (φ (X a)) = _
      rcases a with i | (i | i)
      · change ψ (φ (V i)) = e (ρ (V i))
        have hvi : ρ (V i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨i,rfl⟩))
        rw [hv, map_zero, hvi, map_zero]
      · fin_cases i
        · exact hw' 0 0
        · exact hw' 0 1
        · exact hw' 0 2
        · exact hw' 1 1
        · exact hw' 1 2
        · exact hw' 2 2
      · rw [hY]
        unfold ψ Y
        rw [eval₂Hom_X']
        rfl
  intro P hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply he
  change g P = e 0
  rw [← comp, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero, map_zero]

end WeightedFlag
end

section
namespace WeightedFlag

theorem invariant (R : Type) [CommRing R] (hu : IsUnit (2 : R)) :
    let I := Fin 50 ⊕ (Fin 6 ⊕ Fin 2)
    let J := Fin 3 ⊕ Fin 2
    let A := MvPolynomial I R
    let B := MvPolynomial J R
    let Y : J → B := MvPolynomial.X
    let Z := fun i => Y (Sum.inl i)
    let F : Fin 6 → B := ![Z 0 ^ 2,Z 0 * Z 1,Z 0 * Z 2,Z 1 ^ 2,Z 1 * Z 2,Z 2 ^ 2]
    let φ : A →ₐ[R] B := MvPolynomial.aeval
      (Sum.elim (fun _ => 0) (Sum.elim F (fun i => Y (Sum.inr i))))
    let sign : B →ₐ[R] B := MvPolynomial.aeval
      (Sum.elim (fun i => -Z i) (fun i => Y (Sum.inr i)))
    ∀ f : B, (sign f = f ↔ ∃ g : A, φ g = f) := by
  intro I J A B Y Z F φ sign
  let X : I → A := MvPolynomial.X
  let M := fun i => X (Sum.inr (Sum.inl i))
  let Q : Fin 3 → Fin 3 → Fin 6 := ![![0,1,2],![1,3,4],![2,4,5]]
  have hM (i : Fin 6) : φ (M i) = F i := by simp +zetaDelta
  have hY (i : Fin 2) : φ (X (.inr (.inr i))) = Y (.inr i) := by simp +zetaDelta
  have hZ (i : Fin 3) : sign (Z i) = -Z i := by simp +zetaDelta
  have hT (i : Fin 2) : sign (Y (.inr i)) = Y (.inr i) := by simp +zetaDelta
  have hQ (i j : Fin 3) : φ (M (Q i j)) = Z i * Z j := by
    rw [hM]
    fin_cases i <;> fin_cases j <;> simp [Q, F, pow_two] <;> exact mul_comm _ _
  have hF (i : Fin 6) : sign (F i) = F i := by
    fin_cases i <;> simp [F, hZ, pow_two]
  have hfix (g : A) : sign (φ g) = φ g := by
    induction g using MvPolynomial.induction_on with
    | C r => simp +zetaDelta
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      congr 1
      change sign (φ (X i)) = φ (X i)
      rcases i with i | (i | i)
      · simp +zetaDelta
      · change sign (φ (M i)) = φ (M i)
        rw [hM, hF]
      · rw [hY, hT]
  -- Multiplication by a sign-changing variable exchanges the two assertions.
  have lift (f : B) : (∃ g : A, φ g = f + sign f) ∧
      (∀ i, ∃ g : A, φ g = Z i * (f - sign f)) := by
    induction f using MvPolynomial.induction_on with
    | C r =>
      refine ⟨⟨MvPolynomial.C r + MvPolynomial.C r, ?_⟩, fun _ => ⟨0, ?_⟩⟩ <;>
        simp +zetaDelta
    | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp.1
      obtain ⟨b,hb⟩ := hq.1
      refine ⟨⟨a+b, ?_⟩, ?_⟩
      · rw [map_add, ha, hb, map_add]
        ring
      · intro i
        obtain ⟨a',ha'⟩ := hp.2 i
        obtain ⟨b',hb'⟩ := hq.2 i
        refine ⟨a'+b', ?_⟩
        rw [map_add, ha', hb', map_add]
        ring
    | mul_X p j hp =>
      obtain ⟨a,ha⟩ := hp.1
      rcases j with j | j
      · change (∃ g : A, φ g = p * Z j + sign (p * Z j)) ∧
          (∀ i, ∃ g : A, φ g = Z i * (p * Z j - sign (p * Z j)))
        rw [map_mul, hZ]
        obtain ⟨b,hb⟩ := hp.2 j
        refine ⟨⟨b, ?_⟩, fun i => ⟨M (Q i j) * a, ?_⟩⟩
        · rw [hb]
          ring
        · rw [map_mul, hQ, ha]
          ring
      · let y := X (.inr (.inr j))
        change (∃ g : A, φ g = p * Y (.inr j) + sign (p * Y (.inr j))) ∧
          (∀ i, ∃ g : A, φ g = Z i * (p * Y (.inr j) - sign (p * Y (.inr j))))
        rw [map_mul, hT]
        refine ⟨⟨a*y, ?_⟩, ?_⟩
        · rw [map_mul, ha, hY, add_mul]
        · intro i
          obtain ⟨b,hb⟩ := hp.2 i
          refine ⟨b*y, ?_⟩
          rw [map_mul, hb, hY, mul_assoc, sub_mul]
  intro f
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := (lift f).1
    rw [hf, ← two_mul] at hg
    obtain ⟨r,hr⟩ := hu.exists_left_inv
    have hr' : algebraMap R B r * 2 = 1 := by
      simpa only [← one_add_one_eq_two, map_mul, map_one, map_add] using congrArg (algebraMap R B) hr
    refine ⟨algebraMap R A r * g, ?_⟩
    rw [map_mul, φ.commutes, hg, ← mul_assoc, hr', one_mul]
  · rintro ⟨g,rfl⟩
    exact hfix g

end WeightedFlag
end

section
namespace WeightedFlag

private theorem proportional {k ι : Type} [Field k] [IsAlgClosed k] (p q : ι → k)
    (s : k) (hs : s ≠ 0) (h : ∀ i j, p i * p j = s * (q i * q j)) :
    ∃ t : k, t ^ 2 = s ∧ ∀ j, p j = t * q j := by
  classical
  by_cases hq : ∃ i, q i ≠ 0
  · obtain ⟨i, hi⟩ := hq
    have hp : p i ≠ 0 := left_ne_zero_of_mul ((h i i).trans_ne
      (mul_ne_zero hs (mul_ne_zero hi hi)))
    have ht : (p i / q i)^2 = s := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hi), sq, sq]
      exact h i i
    refine ⟨_, ht, fun j => mul_left_cancel₀ hp ?_⟩
    calc
      _ = s * (q i * q j) := h i j
      _ = p i * (p i / q i * q j) := by rw [← ht]; field_simp
  · push Not at hq
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq s zero_lt_two
    refine ⟨t, ht, fun j => ?_⟩
    have hj : p j = 0 := by simpa [hq] using h j j
    simp [hj, hq]

theorem orbit (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] :
    let U := Fin 6 → k
    let V := Fin 12 → k
    let Y := fun p : U =>
      (![p 0 ^ 2,p 0 * p 1,p 1 ^ 2,p 0 * p 2,p 0 * p 3,p 1 * p 2,p 1 * p 3,
        p 4,p 5,p 2 ^ 2,p 2 * p 3,p 3 ^ 2] : V)
    let weighted := fun (t : k) (p : U) =>
      (![t*p 0,t*p 1,t*p 2,t*p 3,t^2*p 4,t^2*p 5] : U)
    (∀ p : U, (Y p = 0 ↔ p = 0)) ∧
    (∀ p q : U, ((∃ s : k, s ≠ 0 ∧ Y p = s • Y q) ↔
      ∃ t : k, t ≠ 0 ∧ p = weighted t q)) := by
  intro U V Y weighted
  have hy (p q : U) (s : k) (hs : s ≠ 0) (h : Y p = s • Y q) :
      ∃ t : k, t ≠ 0 ∧ p = weighted t q := by
    simp [Y, funext_iff, Fin.forall_fin_succ, sq] at h

    have hprod (i j : Fin 4) :
        p (Fin.castAdd 2 i) * p (Fin.castAdd 2 j) =
          s * (q (Fin.castAdd 2 i) * q (Fin.castAdd 2 j)) := by
      fin_cases i <;> fin_cases j <;> simp <;> grind
    obtain ⟨t, ht, hh⟩ := proportional (fun i => p (Fin.castAdd 2 i))
      (fun i => q (Fin.castAdd 2 i)) s hs hprod
    refine ⟨t, fun hz => hs (by simp [← ht, hz]), ?_⟩
    funext i
    fin_cases i
    · exact hh 0
    · exact hh 1
    · exact hh 2
    · exact hh 3
    · change p 4 = t^2 * q 4
      rw [ht]
      tauto
    · change p 5 = t^2 * q 5
      rw [ht]
      tauto
  have h0 : Y 0 = 0 := by funext i; fin_cases i <;> simp [Y, U]
  constructor
  · intro p
    refine ⟨fun h => ?_, fun h => h.symm ▸ h0⟩
    obtain ⟨t, _, ht⟩ := hy p 0 1 one_ne_zero (by simp [h0, h])
    rw [ht]
    funext i
    fin_cases i <;> simp [weighted, U]
  · intro p q
    constructor
    · rintro ⟨s, hs, h⟩
      exact hy p q s hs h
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t^2, pow_ne_zero _ ht, ?_⟩
      funext i
      fin_cases i <;> simp [Y, weighted] <;> ring

end WeightedFlag
end

section
namespace WeightedFlag

theorem boundary (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (b d c : k) (hb : b ≠ 0) :
    let U := Fin 6 → k
    let V := Fin 12 → k
    let F := fun p : U => p 0 * p 5 - p 1 * p 4 - b * p 3 ^ 3 - d * c * p 2 ^ 3
    let Y := fun p : U =>
      (![p 0 ^ 2,p 0 * p 1,p 1 ^ 2,p 0 * p 2,p 0 * p 3,p 1 * p 2,p 1 * p 3,
        p 4,p 5,p 2 ^ 2,p 2 * p 3,p 3 ^ 2] : V)
    let edge := fun p : U => F p = 0 ∧ p 0 = 0 ∧ p 1 = 0
    ∃ r : k, b * r ^ 3 + d * c = 0 ∧
      (∀ p : U, (edge p ↔ p 0 = 0 ∧ p 1 = 0 ∧ p 3 = r * p 2)) ∧
      Set.range (fun p : {p : U // edge p} => Y p.val) =
        Set.range (fun x : Fin 3 → k =>
          (![0,0,0,0,0,0,0,x 0,x 1,x 2,r*x 2,r^2*x 2] : V)) := by
  intro U V F Y edge
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-(d*c)/b) (show 0 < 3 by decide)
  have hr' : b * r^3 = -(d*c) := by rw [hr,mul_div_cancel₀ _ hb]
  have he (p : U) : edge p ↔ p 0 = 0 ∧ p 1 = 0 ∧ p 3 = r * p 2 := by
    have hF (h₀ : p 0 = 0) (h₁ : p 1 = 0) : F p = 0 ↔ p 3 = r * p 2 := by
      have hf : F p = -b * (p 3 - r * p 2)^3 := by
        unfold F
        rw [h₀,h₁,sub_pow_char,mul_pow,← neg_eq_iff_eq_neg.mpr hr']
        ring
      rw [hf]
      simp [hb, sub_eq_zero]
    exact ⟨fun h => ⟨h.2.1,h.2.2,(hF h.2.1 h.2.2).mp h.1⟩,
      fun h => ⟨(hF h.1 h.2.1).mpr h.2.2,h.1,h.2.1⟩⟩
  refine ⟨r,by rw [hr',neg_add_cancel],he,?_⟩
  let Z := fun x : Fin 3 → k => (![0,0,0,0,0,0,0,x 0,x 1,x 2,r*x 2,r^2*x 2] : V)
  have hY (p : U) (hp : edge p) : Y p = Z ![p 4,p 5,p 2^2] := by
    obtain ⟨h₀,h₁,h₃⟩ := (he p).mp hp
    have hmul : p 2 * (r * p 2) = r * p 2 ^ 2 := by ring
    simp [Y,Z,h₀,h₁,h₃,hmul,mul_pow]
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨![p.val 4,p.val 5,p.val 2^2],(hY p.val p.property).symm⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (x 2) (show 0 < 2 by decide)
    let p : U := ![0,0,t,r*t,x 0,x 1]
    have hp : edge p := (he p).mpr ⟨rfl,rfl,rfl⟩
    refine ⟨⟨p,hp⟩, (hY p hp).trans ?_⟩
    apply congrArg Z
    funext i
    fin_cases i <;> simp [p,ht]

end WeightedFlag
end

section
namespace WeightedFlag

theorem rank (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
    (b d c dc : k) (hb : b ≠ 0) (hd : d ≠ 0) (hdc : dc ≠ 0) :
    let U := Fin 6 → k
    let F := fun p : U => p 0 * p 5 - p 1 * p 4 - b * p 3 ^ 3 - d * c * p 2 ^ 3
    let row := fun (p : U) (v : Fin 7 → k) =>
      p 5 * v 0 - p 4 * v 1 - p 1 * v 4 + p 0 * v 5 - d * dc * p 2 ^ 3 * v 6
    ∀ p : U, (F p = 0 → (∃ j : Fin 4, p (Fin.castAdd 2 j) ≠ 0) →
      ∀ j : Fin 4, (p (Fin.castAdd 2 j) = 1 →
        ∀ L : (Fin 7 → k) →ₗ[k] k × k,
          ((∀ v, L v = (v (Fin.castAdd 3 j), row p v)) →
            Function.Surjective L ∧ Module.finrank k ↥(LinearMap.ker L) = 5 ∧
            ∀ H : Module.End k (Fin 58 → k),
              (Nonempty (↥(LinearMap.ker H) ≃ₗ[k] ↥(LinearMap.ker L)) →
                Module.finrank k ↥(LinearMap.range H) = 53)))) := by
  intro U F row p hp hex j _ L hL
  have hsurj : Function.Surjective L := by
    rintro ⟨x, y⟩
    -- Set all four possible chart coordinates equal to x.
    have solve (u v w : k)
        (h : p 5 * x - p 4 * x - p 1 * u + p 0 * v - d * dc * p 2 ^ 3 * w = y) :
        ∃ a, L a = (x, y) := by
      refine ⟨![x,x,x,x,u,v,w], ?_⟩
      rw [hL]
      apply Prod.ext
      · fin_cases j <;> rfl
      · exact h
    by_cases h1 : p 1 = 0
    · by_cases h0 : p 0 = 0
      · have h2 : p 2 ≠ 0 := by
          intro hh
          simp [F, h0, h1, hh, hb] at hp
          obtain ⟨i, hi⟩ := hex
          apply hi
          fin_cases i
          · exact h0
          · exact h1
          · exact hh
          · exact hp
        have hn : d * dc * p 2 ^ 3 ≠ 0 := mul_ne_zero (mul_ne_zero hd hdc) (pow_ne_zero _ h2)
        apply solve 0 0 ((p 5 * x - p 4 * x - y) / (d * dc * p 2 ^ 3))
        rw [mul_div_cancel₀ _ hn]
        ring
      · apply solve 0 ((y - (p 5 * x - p 4 * x)) / p 0) 0
        rw [mul_div_cancel₀ _ h0]
        ring
    · apply solve ((p 5 * x - p 4 * x - y) / p 1) 0 0
      rw [mul_div_cancel₀ _ h1]
      ring
  have hker : Module.finrank k (LinearMap.ker L) = 5 := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simp [Module.finrank_prod] at h
    omega
  refine ⟨hsurj, hker, ?_⟩
  rintro H ⟨e⟩
  have h := H.finrank_range_add_finrank_ker
  rw [e.finrank_eq, hker] at h
  simp at h
  omega

end WeightedFlag
end

theorem Conjectures.LanglandsBridges.WeightedFlagBoundaryAndCriticalIdeal : (by
  classical
  exact
    (∀ (R : Type) [CommRing R], (IsUnit (2 : R) →
      let I := Fin 50 ⊕ (Fin 6 ⊕ Fin 2)
      let J := Fin 3 ⊕ Fin 2
      let A := MvPolynomial I R
      let B := MvPolynomial J R
      let X : I → A := MvPolynomial.X
      let Y : J → B := MvPolynomial.X
      let V := fun i => X (Sum.inl i)
      let M := fun i => X (Sum.inr (Sum.inl i))
      let W : Matrix (Fin 3) (Fin 3) A :=
        !![M 0,M 1,M 2; M 1,M 3,M 4; M 2,M 4,M 5]
      let Z := fun i => Y (Sum.inl i)
      let F : Fin 6 → B := ![Z 0 ^ 2,Z 0 * Z 1,Z 0 * Z 2,Z 1 ^ 2,Z 1 * Z 2,Z 2 ^ 2]
      let H := (∑ i, V i ^ 2) + W.det
      let φ : A →ₐ[R] B := MvPolynomial.aeval
        (Sum.elim (fun _ => 0) (Sum.elim F (fun i => Y (Sum.inr i))))
      let sign : B →ₐ[R] B := MvPolynomial.aeval
        (Sum.elim (fun i => -Z i) (fun i => Y (Sum.inr i)))
      let C := Ideal.span (insert H (Set.range (fun i : I => MvPolynomial.pderiv i H)))
      C = Ideal.span (Set.range V ∪ Set.range (fun p : Fin 3 × Fin 3 => W.adjugate p.1 p.2)) ∧
      C = RingHom.ker φ.toRingHom ∧
      (∀ f : B, (sign f = f ↔ ∃ g : A, φ g = f)))) ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] (b d c dc : k),
      b ≠ 0 → d ≠ 0 → dc ≠ 0 →
      let U := Fin 6 → k
      let V := Fin 12 → k
      let F := fun p : U => p 0 * p 5 - p 1 * p 4 - b * p 3 ^ 3 - d * c * p 2 ^ 3
      let Y := fun p : U =>
        (![p 0 ^ 2,p 0 * p 1,p 1 ^ 2,p 0 * p 2,p 0 * p 3,p 1 * p 2,p 1 * p 3,
          p 4,p 5,p 2 ^ 2,p 2 * p 3,p 3 ^ 2] : V)
      let weighted := fun (t : k) (p : U) =>
        (![t*p 0,t*p 1,t*p 2,t*p 3,t^2*p 4,t^2*p 5] : U)
      let edge := fun p : U => F p = 0 ∧ p 0 = 0 ∧ p 1 = 0
      let row := fun (p : U) (v : Fin 7 → k) =>
        p 5 * v 0 - p 4 * v 1 - p 1 * v 4 + p 0 * v 5 - d * dc * p 2 ^ 3 * v 6
      (∀ p : U, (Y p = 0 ↔ p = 0)) ∧
      (∀ p q : U, ((∃ s : k, s ≠ 0 ∧ Y p = s • Y q) ↔
        ∃ t : k, t ≠ 0 ∧ p = weighted t q)) ∧
      (∃ r : k, b * r ^ 3 + d * c = 0 ∧
        (∀ p : U, (edge p ↔ p 0 = 0 ∧ p 1 = 0 ∧ p 3 = r * p 2)) ∧
        Set.range (fun p : {p : U // edge p} => Y p.val) =
          Set.range (fun x : Fin 3 → k =>
            (![0,0,0,0,0,0,0,x 0,x 1,x 2,r*x 2,r^2*x 2] : V))) ∧
      ∀ p : U, (F p = 0 → (∃ j : Fin 4, p (Fin.castAdd 2 j) ≠ 0) →
        ∀ j : Fin 4, (p (Fin.castAdd 2 j) = 1 →
          ∀ L : (Fin 7 → k) →ₗ[k] k × k,
            ((∀ v, L v = (v (Fin.castAdd 3 j), row p v)) →
              Function.Surjective L ∧ Module.finrank k ↥(LinearMap.ker L) = 5 ∧
              ∀ H : Module.End k (Fin 58 → k),
                (Nonempty (↥(LinearMap.ker H) ≃ₗ[k] ↥(LinearMap.ker L)) →
                  Module.finrank k ↥(LinearMap.range H) = 53))))) := by
  classical
  constructor
  · intro R _ hu
    have he := WeightedFlag.critical R hu
    exact ⟨he, he.trans (WeightedFlag.kerVeronese R), WeightedFlag.invariant R hu⟩
  · intro k _ _ _ b d c dc hb hd hdc
    obtain ⟨hy, horb⟩ := WeightedFlag.orbit k
    exact ⟨hy, horb, WeightedFlag.boundary k b d c hb, WeightedFlag.rank k b d c dc hb hd hdc⟩
