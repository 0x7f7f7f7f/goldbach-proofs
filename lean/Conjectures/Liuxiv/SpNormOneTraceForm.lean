import Mathlib

private theorem spGenerator (K E : Type) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (n : ℕ) (hn : 0 < n) (hd : Module.finrank K E = 2*n) :
    let Q := Fintype.card K ^ n
    ∃ z : Eˣ, orderOf z = Q+1 ∧
      ∀ W : Submodule K E, (∀ x ∈ W, z.val * x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  classical
  intro Q
  have hQ : 1 < Q := one_lt_pow₀ Fintype.one_lt_card hn.ne'
  have hcard : Fintype.card E = Q^2 := by
    rw [Module.card_eq_pow_finrank (K := K),hd,mul_comm 2,pow_mul]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hv : Q+1 ∣ orderOf g := by
    rw [hg,Nat.card_eq_fintype_card,Fintype.card_units,hcard]
    refine ⟨Q-1,?_⟩
    rw [Nat.mul_sub,Nat.mul_one,add_mul,one_mul,sq]
    omega
  let z := g^(orderOf g / (Q+1))
  have hz : orderOf z = Q+1 := orderOf_pow_orderOf_div (orderOf_pos g).ne' hv
  refine ⟨z,hz,?_⟩
  let F := IntermediateField.adjoin K ({z.val} : Set E)
  have htop : F = ⊤ := by
    apply IntermediateField.finrank_eq_one_iff_eq_top.mp
    have hpos : 0 < Module.finrank F E := Module.finrank_pos
    by_contra hne
    have h2 : 2 ≤ Module.finrank F E := by omega
    have hmul := Module.finrank_mul_finrank K F E
    rw [hd] at hmul
    have hsmall : Module.finrank K F ≤ n := by
      have := Nat.mul_le_mul_left (Module.finrank K F) h2
      omega
    let _ : Fintype F := Fintype.ofFinite _
    let a : F := ⟨z.val,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩
    have ha : a ≠ 0 := fun h => z.ne_zero (congrArg (fun x : F => x.val) h)
    have hp : z ^ (Fintype.card F - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_one]
      exact congrArg (fun x : F => x.val) (FiniteField.pow_card_sub_one_eq_one a ha)
    have hdvd := orderOf_dvd_of_pow_eq_one hp
    rw [hz] at hdvd
    have hle := Nat.le_of_dvd (show 0 < Fintype.card F - 1 from Nat.sub_pos_of_lt Fintype.one_lt_card) hdvd
    have hcf : Fintype.card F ≤ Q := by
      rw [Module.card_eq_pow_finrank (K := K)]
      exact Nat.pow_le_pow_right Fintype.card_pos hsmall
    omega
  intro W hW
  by_cases hw : W = ⊥
  · exact .inl hw
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have hmul (a : E) (ha : a ∈ Algebra.adjoin K ({z.val} : Set E)) :
      ∀ y ∈ W, a*y ∈ W := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hW
    | algebraMap r =>
      intro y hy
      rw [← Algebra.smul_def]
      exact W.smul_mem _ hy
    | add a b _ _ h₁ h₂ =>
      intro y hy
      rw [add_mul]
      exact W.add_mem (h₁ y hy) (h₂ y hy)
    | mul a b _ _ h₁ h₂ =>
      intro y hy
      rw [mul_assoc]
      exact h₁ _ (h₂ y hy)
  right
  apply top_unique
  intro y _
  have hmem : y/x ∈ Algebra.adjoin K ({z.val} : Set E) := by
    rw [← IntermediateField.adjoin_toSubalgebra,show IntermediateField.adjoin K ({z.val} : Set E) = ⊤ from htop]
    exact IntermediateField.mem_top
  simpa only [div_mul_cancel₀ _ hx0] using hmul (y/x) hmem x hx

theorem Conjectures.Liuxiv.SpNormOneTraceForm : (∀ (K E : Type) [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
    (n : ℕ), 0 < n → Module.finrank K E = 2 * n →
  let Q := Fintype.card K ^ n
  ∃ z : Eˣ, orderOf z = Q + 1 ∧
    let c := z.val - z.val ^ Q
    ∃ B : E →ₗ[K] E →ₗ[K] K,
    (∀ x y, B x y = Algebra.trace K E (c * x * y ^ Q)) ∧
    (∀ x, B x x = 0) ∧
    (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    (∀ x y, B (z.val * x) (z.val * y) = B x y) ∧
    ∀ W : Submodule K E, (∀ x ∈ W, z.val * x ∈ W) → W = ⊥ ∨ W = ⊤) := by
  classical
  intro K E _ _ _ _ _ n hn hd Q
  obtain ⟨z,hz,hw⟩ := spGenerator K E n hn hd
  change orderOf z = Q+1 at hz
  have hQ : 1 < Q := one_lt_pow₀ Fintype.one_lt_card hn.ne'
  have hcard : Fintype.card E = Q^2 := by
    rw [Module.card_eq_pow_finrank (K := K),hd,mul_comm 2,pow_mul]
  let F := (FiniteField.frobeniusAlgEquivOfAlgebraic K E)^n
  have hF (y : E) : F y = y^Q := by
    unfold F
    rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  have hFF (y : E) : (y^Q)^Q = y := by
    rw [← pow_mul,← sq,← hcard,FiniteField.pow_card]
  have hnorm : z.val * z.val^Q = 1 := by
    rw [← pow_succ',← hz,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
  have hc : z.val - z.val^Q ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he] at hnorm
    have he2 : z^2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,sq,hnorm,Units.val_one]
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one he2)
    omega
  refine ⟨z,hz,?_⟩
  intro c
  let B := (Algebra.traceForm K E).compl₁₂ (LinearMap.mul K E c) F.toLinearMap
  have hB (x y : E) : B x y = Algebra.trace K E (c * x * y^Q) := by
    change Algebra.trace K E (c * x * F y) = _
    rw [hF]
  refine ⟨B,hB,?_,?_,?_,hw⟩
  · intro x
    have ht := Algebra.trace_eq_of_algEquiv F (z.val*x*x^Q)
    rw [hF,mul_pow,mul_pow,hFF] at ht
    rw [hB]
    unfold c
    rw [sub_mul,sub_mul,map_sub,← ht,mul_right_comm (z.val^Q),sub_self]
  · intro x hx
    have he : c * x = 0 := (traceForm_nondegenerate K E).1 _ (by
      intro y
      obtain ⟨a,rfl⟩ := F.surjective y
      exact hx a)
    exact (mul_eq_zero.mp he).resolve_left hc
  · intro x y
    rw [hB,hB,mul_pow]
    congr 1
    calc
      _ = (z.val * z.val^Q) * (c * x * y^Q) := by ring
      _ = _ := by rw [hnorm,one_mul]

