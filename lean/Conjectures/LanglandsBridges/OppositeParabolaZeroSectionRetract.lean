import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.List.OfFn

private theorem op_swap {G : Type} [Group G] (a b c d : G) (h : Commute b c) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [← mul_assoc, mul_assoc a b c, h.eq, ← mul_assoc a c b, mul_assoc (a * c) b d]

private theorem op_list {k G : Type} [Field k] [Group G] (f : k → k → G)
    (hzero : f 0 0 = 1) (hadd : ∀ a b c d, f (a + c) (b + d) = f a b * f c d)
    {n : ℕ} (x y : Fin n → k) :
    (List.ofFn (fun i => f (x i) (y i))).prod = f (∑ i, x i) (∑ i, y i) := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ x, Fin.sum_univ_succ y, hadd]
    exact congrArg (fun z => f (x 0) (y 0) * z)
      (ih (fun i => x i.succ) (fun i => y i.succ))

private theorem op_group {k : Type} [Field k] {m s : ℕ} (site : Fin m → Fin s) :
    let V := Fin m → k
    let tot := fun (x : V) (j : Fin s) =>
      ∑ i ∈ Finset.univ.filter (fun i => site i = j), x i
    let sq := fun x : V => fun i => (x i)^2
    (∀ x : V, (∀ j, tot x j = 0) → ∀ j, tot (sq x) j = 0) →
    ∀ (G : Type) [Group G] (X : Fin s → Fin 4 → k → G),
      (∀ j l, X j l 0 = 1) →
      (∀ j l u v, X j l (u+v) = X j l u * X j l v) →
      (∀ j l d u v, Commute (X j l u) (X j d v)) →
      let g := fun (j : Fin s) (a b : k) =>
        X j 0 a * X j 1 a * X j 2 b * X j 3 b
      let last := fun (j : Fin s) (a b : V) =>
        (List.ofFn (fun i : Fin m =>
          if site i = j then g j (a i) (b i) else 1)).prod
      (∀ j a b, last j a b = g j (tot a j) (tot b j)) ∧
      (∀ x, (∀ j, tot x j = 0) → ∀ j, last j x (sq x) = 1) := by
  intro V tot sq hsq G _ X hz ha hc g last
  have hg0 (j : Fin s) : g j 0 0 = 1 := by simp [g, hz]
  have hg (j : Fin s) (a b c d : k) : g j (a + c) (b + d) = g j a b * g j c d := by
    dsimp only [g]
    rw [ha, ha, ha, ha]
    have h₁ := hc j 0 1 c a
    have h₂ := (hc j 0 2 c b).mul_left (hc j 1 2 c b)
    have h₃ := ((hc j 0 3 c b).mul_left (hc j 1 3 c b)).mul_left (hc j 2 3 d b)
    rw [op_swap _ _ _ _ h₁, op_swap _ _ _ _ h₂, op_swap _ _ _ _ h₃]
  have hl (j : Fin s) (a b : V) : last j a b = g j (tot a j) (tot b j) := by
    let x := fun i => if site i = j then a i else 0
    let y := fun i => if site i = j then b i else 0
    have heq : (fun i => if site i = j then g j (a i) (b i) else 1) =
        (fun i => g j (x i) (y i)) := by
      funext i
      by_cases hi : site i = j <;> simp [x, y, hi, hg0]
    dsimp only [last, tot]
    rw [heq, op_list (g j) (hg0 j) (hg j) x y, Finset.sum_filter, Finset.sum_filter]
  refine ⟨hl, ?_⟩
  intro x hx j
  rw [hl, hx j, hsq x hx j, hg0]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.OppositeParabolaZeroSectionRetract : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (m s : ℕ)
      (site : Fin m → Fin s), 0 < s → Function.Surjective site →
      let V := Fin m → k
      let A := MvPolynomial (Fin m) k
      let Z := Ideal.span (Set.range (fun i : Fin m =>
        (MvPolynomial.X i : A)^3))
      let O := Ideal.span (Set.range (MvPolynomial.X : Fin m → A))
      let tot := fun (x : V) (j : Fin s) =>
        ∑ i ∈ Finset.univ.filter (fun i => site i = j), x i
      let π := fun a b : k => a^2 + b
      let sq := fun x : V => fun i => (x i)^2
      Ideal.radical Z = O ∧
      (∀ x : V, ((∀ i, x i * (sq x i) = 0) ↔ x = 0)) ∧
      (∀ (a b : V) (j : Fin s),
        π (tot a j) (tot b j) = tot (fun i => π (a i) (b i)) j) ∧
      (∀ x : V, (∀ j, tot x j = 0) → ∀ j, tot (sq x) j = 0) ∧
      (∀ (G : Type) [Group G] (X : Fin s → Fin 4 → k → G),
        (∀ j l, X j l 0 = 1) →
        (∀ j l u v, X j l (u+v) = X j l u * X j l v) →
        (∀ j l d u v, Commute (X j l u) (X j d v)) →
        let g := fun (j : Fin s) (a b : k) =>
          X j 0 a * X j 1 a * X j 2 b * X j 3 b
        let last := fun (j : Fin s) (a b : V) =>
          (List.ofFn (fun i : Fin m =>
            if site i = j then g j (a i) (b i) else 1)).prod
        (∀ j a b, last j a b = g j (tot a j) (tot b j)) ∧
        (∀ x, (∀ j, tot x j = 0) → ∀ j, last j x (sq x) = 1)) ∧
      ∀ (R B : Type) [Ring R] [Ring B]
        (p f h : R) (bang star : R → B)
        (τ e a b c d : B),
        p*p = p → f*p = f → p*h = h →
        (∀ u v, star (u*v) = star u * star v ∧ bang (u*v) = bang u * bang v) →
        (∀ u v, p*u*p = u → p*v*p = v → star u = star v → u = v) →
        e = star p → τ * bang p = e →
        (∀ x, τ * bang x = star x * τ) →
        b*a = bang f → d*c = star h →
        d*c*τ*b*a = e →
        h*f = p ∧
        (∀ (S : Type) [Ring S] (pull : R →+* S),
          pull h * pull f = pull p ∧
          (pull f * pull h) * (pull f * pull h) = pull f * pull h)) := by
  classical
  intro k _ _ m s site _ _ V A Z O tot π sq
  have hsq (x : V) (j : Fin s) : (tot x j)^2 = tot (sq x) j :=
    map_sum (frobenius k 2) x (Finset.univ.filter (fun i => site i = j))
  have hz (x : V) (hx : ∀ j, tot x j = 0) (j : Fin s) : tot (sq x) j = 0 := by
    rw [← hsq, hx]
    exact zero_pow (by decide)
  refine ⟨?_, ?_, ?_, hz, op_group site hz, ?_⟩
  · have hp : O.IsPrime := MvPolynomial.isPrime_idealOfVars (Fin m) k
    apply le_antisymm
    · apply hp.radical_le_iff.mpr
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hx : (MvPolynomial.X i : A) ∈ O := Ideal.subset_span (Set.mem_range_self i)
      change (MvPolynomial.X i : A)^3 ∈ O
      rw [pow_succ]
      exact O.mul_mem_left _ hx
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨3,Ideal.subset_span ⟨i,rfl⟩⟩
  · intro x
    constructor
    · intro h
      funext i
      by_contra hne
      exact mul_ne_zero hne (pow_ne_zero 2 hne) (h i)
    · rintro rfl i
      exact zero_mul _
  · intro a b j
    unfold π
    rw [hsq]
    unfold tot sq
    rw [Finset.sum_add_distrib]
  · intro R B _ _ p f h bang star τ e a b c d hp hf hh hmap hinj he hτ hnat hba hdc heq
    have htf : τ * bang f = star f := by
      calc
        _ = τ * bang (f*p) := by rw [hf]
        _ = star f * star p := by
          rw [(hmap _ _).2, ← mul_assoc, hnat, mul_assoc, hτ, he]
        _ = star f := by rw [← (hmap _ _).1, hf]
    have hhf : h*f = p := by
      apply hinj
      · rw [← mul_assoc p h, hh, mul_assoc, hf]
      · rw [hp, hp]
      · rw [mul_assoc _ b a, hba, hdc, mul_assoc, htf] at heq
        rw [(hmap _ _).1, heq, he]
    refine ⟨hhf, ?_⟩
    intro S _ pull
    have h1 : pull h * pull f = pull p := by rw [← map_mul, hhf]
    refine ⟨h1, ?_⟩
    rw [mul_assoc, ← mul_assoc (pull h), h1, ← map_mul, hh]
