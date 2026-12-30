import Mathlib

theorem Conjectures.LanglandsBridges.V217Part10ClosedFibersUniformPower : (by
  classical
  exact
    ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
      (A : Type) [Ring A] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
      (M : Type) [AddCommGroup M] [Module ℂ M] [Module B M] [Module A M]
      [IsScalarTower ℂ B M] [IsScalarTower B A M] [IsScalarTower ℂ A M]
      [IsNoetherian A M] (q : B),
      Module.rank ℂ M ≤ Cardinal.aleph0 →
      (∀ I : Ideal B, I.IsMaximal → q ∉ I → I • (⊤ : Submodule B M) = ⊤) →
      ∃ n : ℕ, 0 < n ∧ ∀ v : M, q ^ n • v = 0) := by
  classical
  intro B _ _ _ A _ _ _ _ M _ _ _ _ _ _ _ _ q hrank hI
  by_contra hcon
  have hc : ∀ (b : B) (x : A) (v : M), b • x • v = x • b • v := fun b x v => smul_comm b x v
  let β : B → (M →ₗ[A] M) := fun b => { toFun := fun v => b • v, map_add' := fun x y => smul_add b x y, map_smul' := fun x v => smul_comm b x v }
  have hβ : ∀ b v, β b v = b • v := fun _ _ => rfl
  have hPs : ∀ (P : Submodule A M) (b : B) (v : M), v ∈ P → b • v ∈ P := fun P b v hv => by
    rw [← algebraMap_smul A b v]; exact P.smul_mem _ hv
  -- saturation of a submodule with respect to `q`
  have sat : ∀ R : Submodule A M, ∃ n : ℕ, ∀ v, q ^ (n+1) • v ∈ R → q ^ n • v ∈ R := by
    intro R
    let K : ℕ →o Submodule A M := ⟨fun n => R.comap (β (q ^ n)), monotone_nat_of_le_succ fun n v hv => by
      change q ^ (n+1) • v ∈ R
      rw [pow_succ', mul_smul]
      exact hPs R q _ hv⟩
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian A M› K
    refine ⟨n, fun v hv => ?_⟩
    have : v ∈ K n := by rw [hn (n+1) (Nat.le_succ n)]; exact hv
    exact this
  let S : Set (Submodule A M) := {P | P ≠ ⊤ ∧ ∀ v, q • v ∈ P → v ∈ P}
  have hS : S.Nonempty := by
    obtain ⟨n, hn⟩ := sat ⊥
    refine ⟨(⊥ : Submodule A M).comap (β (q ^ n)), fun h => hcon ⟨n+1, Nat.succ_pos n, fun v => ?_⟩, fun v hv => ?_⟩
    · have hv : v ∈ (⊥ : Submodule A M).comap (β (q ^ n)) := by rw [h]; trivial
      have hv' : q ^ n • v = 0 := hv
      rw [pow_succ', mul_smul, hv', smul_zero]
    · refine hn v ?_
      rw [pow_succ, mul_smul]; exact hv
  obtain ⟨P, ⟨hP1, hP2⟩, hPm⟩ := (wellFounded_gt (α := Submodule A M)).has_min S hS
  have hmax : ∀ Q : Submodule A M, P ≤ Q → (∀ v, q • v ∈ Q → v ∈ Q) → Q = P ∨ Q = ⊤ := by
    intro Q hPQ hQ
    by_cases hT : Q = ⊤
    · exact Or.inr hT
    · exact Or.inl ((eq_or_lt_of_le hPQ).resolve_right (hPm Q ⟨hT, hQ⟩)).symm
  obtain ⟨v0, hv0⟩ : ∃ v, v ∉ P := by
    by_contra h
    push Not at h
    exact hP1 (eq_top_iff.mpr fun v _ => h v)
  have hqn : ∀ (n : ℕ) v, q ^ n • v ∈ P → v ∈ P := by
    intro n
    induction n with
    | zero => intro v hv; rwa [pow_zero, one_smul] at hv
    | succ n ih => intro v hv; rw [pow_succ', mul_smul] at hv; exact ih v (hP2 _ hv)
  have dich : ∀ b : B, (∀ v, b • v ∈ P) ∨ (∀ v, b • v ∈ P → v ∈ P) := by
    intro b
    rcases hmax (P.comap (β b)) (fun v hv => hPs P b v hv) (fun v hv => by
      have h : b • q • v ∈ P := hv
      rw [smul_comm] at h
      exact hP2 _ h) with h | h
    · right; intro v hv
      have : v ∈ P.comap (β b) := hv
      rwa [h] at this
    · left; intro v
      have : v ∈ P.comap (β b) := by rw [h]; trivial
      exact this
  have key : ∀ b : B, ∃ l : ℂ, ∀ v, (b - algebraMap ℂ B l) • v ∈ P := by
    intro b
    by_contra hno
    push Not at hno
    have inj : ∀ l : ℂ, ∀ v, (b - algebraMap ℂ B l) • v ∈ P → v ∈ P := fun l =>
      (dich _).resolve_left fun h => by obtain ⟨v, hv⟩ := hno l; exact hv (h v)
    have im : ∀ l : ℂ, ∃ (m : ℕ) (w : M), q ^ m • v0 - (b - algebraMap ℂ B l) • w ∈ P := by
      intro l
      obtain ⟨m, hm⟩ := sat (P ⊔ LinearMap.range (β (b - algebraMap ℂ B l)))
      have hle : P ≤ (P ⊔ LinearMap.range (β (b - algebraMap ℂ B l))).comap (β (q ^ m)) :=
        fun v hv => Submodule.mem_sup_left (hPs P _ v hv)
      rcases hmax _ hle (fun v hv => hm v (by rw [pow_succ, mul_smul]; exact hv)) with h | h
      · exfalso
        apply hv0
        apply inj l
        rw [← h]
        exact Submodule.mem_sup_right ⟨q ^ m • v0, smul_comm _ _ _⟩
      · have : v0 ∈ (P ⊔ LinearMap.range (β (b - algebraMap ℂ B l))).comap (β (q ^ m)) := by rw [h]; trivial
        obtain ⟨y, hy, z, ⟨w, hw⟩, hyz⟩ := Submodule.mem_sup.mp this
        refine ⟨m, w, ?_⟩
        have e : q ^ m • v0 = y + (b - algebraMap ℂ B l) • w := by
          rw [← hβ (b - _) w, hw, hyz]; rfl
        rw [e, add_sub_cancel_right]; exact hy
    choose m w hw using im
    have poly : ∀ p : Polynomial ℂ, p ≠ 0 → ∀ v, Polynomial.aeval b p • v ∈ P → v ∈ P := by
      intro p
      induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
      | _ d ih =>
        intro hp v hv
        by_cases h0 : p.degree = 0
        · rw [Polynomial.eq_C_of_degree_eq_zero h0] at hv hp
          have hc0 : p.coeff 0 ≠ 0 := fun h => hp (by rw [h, Polynomial.C_0])
          rw [Polynomial.aeval_C] at hv
          have h2 := hPs P (algebraMap ℂ B (p.coeff 0)⁻¹) _ hv
          rwa [smul_smul, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_smul] at h2
        · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p h0
          obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha
          have hr : r ≠ 0 := right_ne_zero_of_mul hp
          have hdeg : r.natDegree < d := by
            rw [← hd, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hr, Polynomial.natDegree_X_sub_C]
            omega
          rw [map_mul, mul_smul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hv
          exact ih _ hdeg r rfl hr v (inj a _ hv)
    have fib : ∀ N : ℕ, {l : ℂ | m l = N}.Countable := by
      intro N
      have li : LinearIndependent ℂ (fun l : {l : ℂ | m l = N} => w l) := by
        rw [linearIndependent_iff']
        intro s g hs i hi
        let t : {l : ℂ | m l = N} → Polynomial ℂ := fun i =>
          Polynomial.C (g i) * ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (j : ℂ))
        let pr : Polynomial ℂ := ∏ j ∈ s, (Polynomial.X - Polynomial.C (j : ℂ))
        have hp : ∑ i ∈ s, t i = 0 := by
          by_contra hne
          apply hv0
          apply hqn N
          apply poly _ hne
          have e : Polynomial.aeval b (∑ i ∈ s, t i) • (q ^ N • v0) =
              ∑ i ∈ s, Polynomial.aeval b (t i) • (q ^ N • v0 - (b - algebraMap ℂ B i) • w i) := by
            have z : ∑ i ∈ s, Polynomial.aeval b (t i) • ((b - algebraMap ℂ B i) • w i) = 0 := by
              have : ∀ i ∈ s, Polynomial.aeval b (t i) • ((b - algebraMap ℂ B i) • w i) =
                  Polynomial.aeval b pr • (g i • w i) := by
                intro i hi
                have h1 : t i * (Polynomial.X - Polynomial.C (i : ℂ)) = pr * Polynomial.C (g i) := by
                  change _ = (∏ j ∈ s, (Polynomial.X - Polynomial.C (j : ℂ))) * _
                  rw [← Finset.mul_prod_erase s _ hi]; ring
                have h2 := congrArg (Polynomial.aeval b) h1
                rw [map_mul (Polynomial.aeval b) (t i), map_mul (Polynomial.aeval b) pr, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at h2
                rw [smul_smul, h2, mul_smul, algebraMap_smul]
              rw [Finset.sum_congr rfl this, ← Finset.smul_sum, hs, smul_zero]
            simp only [smul_sub, Finset.sum_sub_distrib]
            rw [z, sub_zero, map_sum, Finset.sum_smul]
          rw [e]
          refine P.sum_mem fun i _ => hPs P _ _ ?_
          have h3 := hw i
          rwa [show m i = N from i.2] at h3
        have h4 := congrArg (Polynomial.eval (i : ℂ)) hp
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i, Polynomial.eval_zero, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_prod] at h4
        · refine (mul_eq_zero.mp h4).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
        · intro j _ hji
          rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, hi⟩), mul_zero]
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        · intro h; exact absurd hi h
      exact Cardinal.le_aleph0_iff_set_countable.mp (li.cardinal_le_rank.trans hrank)
    apply not_countable_complex
    refine (Set.countable_iUnion fib).mono fun l _ => ?_
    exact Set.mem_iUnion.mpr ⟨m l, rfl⟩
  let J : Ideal B := Module.annihilator B (M ⧸ P)
  have hJ : ∀ b, b ∈ J ↔ ∀ v, b • v ∈ P := by
    intro b
    rw [Module.mem_annihilator]
    constructor
    · intro h v
      rw [← Submodule.Quotient.mk_eq_zero P, Submodule.Quotient.mk_smul]
      exact h _
    · intro h y
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P y
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact h v
  have hJm : J.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => hv0 (by simpa using (hJ 1).mp h v0), fun J' x hle hx hx' => ?_⟩
    obtain ⟨l, hl⟩ := key x
    have h1 : x - algebraMap ℂ B l ∈ J := (hJ _).mpr hl
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero] at h1
      exact hx h1
    have h2 : algebraMap ℂ B l ∈ J' := by
      have := J'.sub_mem hx' (hle h1)
      rwa [sub_sub_cancel] at this
    have h3 := J'.mul_mem_left (algebraMap ℂ B l⁻¹) h2
    rwa [← map_mul, inv_mul_cancel₀ hl0, map_one] at h3
  have hqJ : q ∉ J := fun h => hv0 (hP2 _ ((hJ q).mp h v0))
  have htop := hI J hJm hqJ
  have hle : J • (⊤ : Submodule B M) ≤ P.restrictScalars B :=
    Submodule.smul_le.mpr fun b hb v _ => (hJ b).mp hb v
  rw [htop] at hle
  exact hv0 (hle (Submodule.mem_top (x := v0)))
