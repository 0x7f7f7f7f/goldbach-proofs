import Mathlib
open Polynomial
private theorem drinfeldPoly : (∀ (k : Type) [Field k] [Fintype k] (g : AlgebraicClosure k),
  let q := Fintype.card k
  let K := AlgebraicClosure k
  let f : Polynomial K := Polynomial.X * (Polynomial.X ^ q - Polynomial.C g)
  (∃ u : K, u ^ q = g ∧
    (∀ a b : K, (a*b = 0 ∧ a^q + b = g) ↔ (a = 0 ∧ b = g) ∨ (a = u ∧ b = 0)) ∧
    f = (Polynomial.X : Polynomial K) * ((Polynomial.X : Polynomial K) - Polynomial.C u)^q ∧
    f.roots = {0} + Multiset.replicate q u ∧ f.roots.card = q+1 ∧
    (g = 0 → f.rootMultiplicity 0 = q+1) ∧
    (g ≠ 0 → f.rootMultiplicity 0 = 1 ∧ f.rootMultiplicity u = q))) := by
  classical
  intro k _ _ g q K f
  have hq : 0 < q := Fintype.card_pos
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq g hq
  obtain ⟨n,hp,hc⟩ := FiniteField.card k (ringChar k)
  have : Fact (Nat.Prime (ringChar k)) := ⟨hp⟩
  have hq' : q = ringChar k ^ (n : ℕ) := hc
  have hpow : f = X * (X - C u)^q := by
    unfold f
    rw [← hu, hq', sub_pow_char_pow, map_pow]
  have hroots : f.roots = {0} + Multiset.replicate q u := by
    rw [hpow, roots_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))),
      roots_X,roots_pow,roots_X_sub_C,Multiset.nsmul_singleton]
  refine ⟨u,hu,?_,hpow,hroots,by simp [hroots,add_comm],?_,?_⟩
  · intro a b
    constructor
    · rintro ⟨hab,hg⟩
      rcases mul_eq_zero.mp hab with h|h
      · exact Or.inl ⟨h,by simpa [h,zero_pow hq.ne'] using hg⟩
      · refine Or.inr ⟨?_,h⟩
        apply sub_eq_zero.mp
        apply eq_zero_of_pow_eq_zero (n := q)
        rw [hq',sub_pow_char_pow,← hq',hu]
        simpa [h,sub_eq_zero] using hg
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [zero_pow hq.ne',hu]
  · intro hg
    have hz : u = 0 := eq_zero_of_pow_eq_zero (hu.trans hg)
    rw [← count_roots, hroots,hz]
    simp [add_comm]
  · intro hg
    have hz : u ≠ 0 := fun h => hg (hu.symm.trans (by rw [h,zero_pow hq.ne']))
    rw [← count_roots, ← count_roots,hroots]
    simp [hz,Multiset.mem_replicate, hz.symm]


private theorem drinfeldCount : (∀ (k : Type) [Field k] [Fintype k],
  let q := Fintype.card k
  ∀ (R : Type) [CommRing R] (ρ : R →+* k), Function.Surjective ρ →
    let N := {L : Submodule R (R × R) //
      (∀ x y, ρ x = 0 → ρ y = 0 → (x,y) ∈ L) ∧ Nat.card ((R × R) ⧸ L) = q}
    Nat.card N = q + 1 ∧
    ∃ φ : Option k ≃ N,
      (∀ x y : R, (x,y) ∈ (φ none).val ↔ ρ x = 0) ∧
      ∀ (m : k) (x y : R), (x,y) ∈ (φ (some m)).val ↔ ρ y = m * ρ x) := by
  classical
  intro k _ _ q R _ ρ hρ N
  let _ : Module R k := Module.compHom k ρ
  let f (m : Option k) : (R × R) →ₗ[R] k :=
    { toFun := fun z => match m with
        | none => ρ z.1
        | some c => ρ z.2 - c * ρ z.1
      map_add' := by
        intro a b
        cases m <;> simp [mul_add] <;> ring
      map_smul' := by
        intro a b
        change _ = ρ a * _
        cases m <;> simp [smul_eq_mul] <;> ring }
  have hsur (m) : Function.Surjective (f m) := by
    intro c
    obtain ⟨x,hx⟩ := hρ c
    cases m with
    | none => exact ⟨(x,0),hx⟩
    | some d => exact ⟨(0,x),by simp [f,hx]⟩
  let d : Option k → N := fun m =>
    ⟨LinearMap.ker (f m), fun x y hx hy => by
      rw [LinearMap.mem_ker]
      cases m <;> simp [f,hx,hy],
      (Nat.card_congr ((f m).quotKerEquivOfSurjective (hsur m)).toEquiv).trans
        Nat.card_eq_fintype_card⟩
  have h0 (x y : R) : (x,y) ∈ (d none).val ↔ ρ x = 0 := Iff.rfl
  have h1 (m : k) (x y : R) : (x,y) ∈ (d (some m)).val ↔ ρ y = m * ρ x :=
    sub_eq_zero
  have hi : Function.Injective d := by
    intro m n h
    have hh (x y : R) : (x,y) ∈ (d m).val ↔ (x,y) ∈ (d n).val := by rw [h]
    cases m <;> cases n
    · rfl
    · exfalso
      simpa [h0,h1] using hh 0 1
    · exfalso
      simpa [h0,h1] using hh 0 1
    · rename_i a b
      obtain ⟨y,hy⟩ := hρ a
      exact congrArg some (by simpa [h0,h1,hy] using hh 1 y)
  have heq (L M : N) (hle : L.val ≤ M.val) : L = M := by
    have hcard : Nat.card ((R × R) ⧸ L.val) = Nat.card ((R × R) ⧸ M.val) :=
      L.property.2.trans M.property.2.symm
    have : Finite ((R × R) ⧸ L.val) := Nat.finite_of_card_ne_zero (by
      rw [L.property.2]
      exact Fintype.card_ne_zero)
    have hj := ((Nat.bijective_iff_surjective_and_card (Submodule.factor hle)).mpr
      ⟨Submodule.factor_surjective hle,hcard⟩).1
    apply Subtype.ext
    refine le_antisymm hle ?_
    intro z hz
    apply (Submodule.Quotient.mk_eq_zero L.val).mp
    apply hj
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero M.val).mpr hz
  have hs : Function.Surjective d := by
    intro L
    by_cases he : ∀ x y : R, (x,y) ∈ L.val → ρ x = 0
    · exact ⟨none,(heq L (d none) (fun z hz => he z.1 z.2 hz)).symm⟩
    push Not at he
    obtain ⟨x,y,hxy,hx⟩ := he
    refine ⟨some (ρ y / ρ x), heq _ _ ?_⟩
    rintro ⟨a,b⟩ hab
    have hba := (h1 _ a b).mp hab
    obtain ⟨r,hr⟩ := hρ (ρ a / ρ x)
    have hdiff : (a,b) - r • (x,y) ∈ L.val := by
      apply L.property.1
      · simp [smul_eq_mul,hr,div_mul_cancel₀ _ hx]
      · simp [smul_eq_mul,hr,hba]
        <;> ring
    exact (sub_add_cancel (a,b) (r • (x,y))) ▸ L.val.add_mem hdiff (L.val.smul_mem r hxy)
  let e := Equiv.ofBijective d ⟨hi,hs⟩
  refine ⟨?_, e, h0, h1⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option]




theorem Conjectures.Liuxiv.DrinfeldFiberLengthNeighbors : (∀ (k : Type) [Field k] [Fintype k] (g : AlgebraicClosure k),
  let q := Fintype.card k
  let K := AlgebraicClosure k
  let f : Polynomial K := Polynomial.X * (Polynomial.X ^ q - Polynomial.C g)
  (∃ u : K, u ^ q = g ∧
    (∀ a b : K, (a*b = 0 ∧ a^q + b = g) ↔ (a = 0 ∧ b = g) ∨ (a = u ∧ b = 0)) ∧
    f = (Polynomial.X : Polynomial K) * ((Polynomial.X : Polynomial K) - Polynomial.C u)^q ∧
    f.roots = {0} + Multiset.replicate q u ∧ f.roots.card = q+1 ∧
    (g = 0 → f.rootMultiplicity 0 = q+1) ∧
    (g ≠ 0 → f.rootMultiplicity 0 = 1 ∧ f.rootMultiplicity u = q)) ∧
  ∀ (R : Type) [CommRing R] (ρ : R →+* k), Function.Surjective ρ →
    let N := {L : Submodule R (R × R) //
      (∀ x y, ρ x = 0 → ρ y = 0 → (x,y) ∈ L) ∧ Nat.card ((R × R) ⧸ L) = q}
    Nat.card N = q + 1 ∧
    ∃ φ : Option k ≃ N,
      (∀ x y : R, (x,y) ∈ (φ none).val ↔ ρ x = 0) ∧
      ∀ (m : k) (x y : R), (x,y) ∈ (φ (some m)).val ↔ ρ y = m * ρ x) := by
  intro k _ _ g q K f
  exact ⟨drinfeldPoly k g, drinfeldCount k⟩
