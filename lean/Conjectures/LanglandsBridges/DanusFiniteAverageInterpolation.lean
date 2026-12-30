import Mathlib

theorem Conjectures.LanglandsBridges.DanusFiniteAverageInterpolation : (by
  classical
  exact
    ∀ (K V : Type) [Group K] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ K V) (p : Module.End ℂ V),
      (∀ x : V, (Set.range (fun k => ρ k x)).Finite) →
      (∀ x : V, p x = x ↔ ∀ k, ρ k x = x) →
      (∀ k, p * ρ k = p) →
      ∀ S : Finset V, ∃ T : Finset K, T.Nonempty ∧
        ∀ x ∈ S, p x = (T.card : ℂ)⁻¹ • ∑ k ∈ T, ρ k x) := by
  intro K V _ _ _ ρ p hfin hfix hp S
  classical
  have hmul : ∀ (g h : K) (x : V), ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x; rw [map_mul]; rfl
  have hone : ∀ x : V, ρ 1 x = x := by intro x; rw [map_one]; rfl
  let H : Subgroup K :=
    { carrier := {g | ∀ x ∈ S, ρ g x = x}
      one_mem' := fun x _ => hone x
      mul_mem' := fun {a b} ha hb x hx => by rw [hmul, hb x hx, ha x hx]
      inv_mem' := fun {a} ha x hx => by
        conv_lhs => rw [← ha x hx]
        rw [← hmul, inv_mul_cancel, hone] }
  have hH : ∀ g, g ∈ H ↔ ∀ x ∈ S, ρ g x = x := fun _ => Iff.rfl
  have hout : ∀ x ∈ S, ∀ g : K, ρ (QuotientGroup.mk g : K ⧸ H).out x = ρ g x := by
    intro x hx g
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [e, hmul, (hH h).1 h.2 x hx]
  let φ : K ⧸ H → (S → V) := fun q x => ρ q.out x.val
  have hφ : Function.Injective φ := by
    intro q1 q2 e
    rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2, QuotientGroup.eq, hH]
    intro x hx
    have : ρ q1.out x = ρ q2.out x := congrFun e ⟨x, hx⟩
    rw [hmul, ← this, ← hmul, inv_mul_cancel, hone]
  have hrange : (Set.range φ).Finite := by
    refine (Set.Finite.pi fun x : S => hfin x.val).subset ?_
    rintro _ ⟨q, rfl⟩ x _
    exact ⟨q.out, rfl⟩
  have : Finite (K ⧸ H) := by
    have := hrange.to_subtype
    exact Finite.of_injective (Set.rangeFactorization φ) (fun a b h => hφ (congrArg Subtype.val h))
  letI := Fintype.ofFinite (K ⧸ H)
  let T : Finset K := Finset.univ.image fun q : K ⧸ H => q.out
  have hinj : Function.Injective fun q : K ⧸ H => q.out := Quotient.out_injective
  have hcard : T.card = Fintype.card (K ⧸ H) := Finset.card_image_of_injective _ hinj
  have hT : T.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk 1))⟩
  refine ⟨T, hT, fun x hx => ?_⟩
  have hsum : ∑ k ∈ T, ρ k x = ∑ q : K ⧸ H, ρ q.out x := Finset.sum_image fun a _ b _ h => hinj h
  have hc0 : (T.card : ℂ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  let y := (T.card : ℂ)⁻¹ • ∑ k ∈ T, ρ k x
  have hy : p y = y := by
    rw [hfix]
    intro g
    simp only [y, map_smul, hsum, map_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
    rw [MulAction.toPerm_apply]
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    change _ = ρ (QuotientGroup.mk (g * q.out) : K ⧸ H).out x
    rw [hout x hx, hmul]
  have hpy : p y = p x := by
    have hk : ∀ k, p (ρ k x) = p x := fun k => LinearMap.congr_fun (hp k) x
    simp only [y, map_smul, map_sum, hk, Finset.sum_const]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [← hpy, hy]
