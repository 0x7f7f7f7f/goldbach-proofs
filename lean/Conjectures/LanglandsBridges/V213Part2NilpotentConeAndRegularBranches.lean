import Mathlib

private theorem tensor_part : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (g : ℕ) (j e : I → ℕ)
      (U V : Type) [AddCommGroup U] [Module ℂ U]
      [AddCommGroup V] [Module ℂ V] (d : U →ₗ[ℂ] V)
      [FiniteDimensional ℂ (V ⧸ LinearMap.range d)],
      let n := (g-1) * ∑ i, (2*j i+1)*e i
      2 ≤ g → (∀ i, 0 < j i) → Function.Injective d →
      Module.finrank ℂ (V ⧸ LinearMap.range d) =
        ∑ i, (j i*(2*g-2)+(g-1))*e i →
      ∃ (q : V →ₗ[ℂ] (Fin n → ℂ)) (s : (Fin n → ℂ) →ₗ[ℂ] V)
        (r : V →ₗ[ℂ] U),
        (∀ x, q (s x) = x) ∧ (∀ u, r (d u) = u) ∧
        (∀ v, d (r v) + s (q v) = v) ∧ (∀ u, q (d u) = 0) ∧
        (∀ (R : Type) [CommRing R] [Algebra ℂ R],
          let idR := (LinearMap.id : R →ₗ[ℂ] R)
          let D := TensorProduct.map idR d
          let Q := TensorProduct.map idR q
          let S := TensorProduct.map idR s
          (∀ x, Q (S x) = x) ∧
          ∀ (v w : TensorProduct ℂ R V),
            (Q v = Q w ↔ ∃! u : TensorProduct ℂ R U, v + D u = w)) ∧
        (∀ x : Fin n → ℂ, ∃ f : ℂ → Fin n → ℂ,
          Continuous f ∧ f 0 = 0 ∧ f 1 = x ∧ ∀ t, f t = t • x)) := by

  classical
  intro I _ g j e U V _ _ _ _ d _ n hg _ hd hdims
  have heq : Module.finrank ℂ (V ⧸ LinearMap.range d) =
      Module.finrank ℂ (Fin n → ℂ) := by
    rw [hdims, Module.finrank_pi, Fintype.card_fin]
    unfold n
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 2*g-2 = 2*(g-1) by omega]
    ring
  obtain ⟨φ⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq heq
  obtain ⟨r, hr⟩ := d.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hd)
  have hrd (u : U) : r (d u) = u := DFunLike.congr_fun hr u
  let p := (LinearMap.range d).mkQ
  let q := φ.toLinearMap.comp p
  have hqd (u : U) : q (d u) = 0 := by
    have hp : p (d u) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨u, rfl⟩
    exact (congrArg φ hp).trans (map_zero φ)
  let f := (LinearMap.id : V →ₗ[ℂ] V) - d.comp r
  have hf : LinearMap.range d ≤ LinearMap.ker f := by
    rintro _ ⟨u, rfl⟩
    exact LinearMap.mem_ker.mpr (by simp [f, hrd])
  let s := ((LinearMap.range d).liftQ f hf).comp φ.symm.toLinearMap
  have hsq (v : V) : s (q v) = v - d (r v) := by
    change (LinearMap.range d).liftQ f hf (φ.symm (φ (p v))) = _
    rw [φ.symm_apply_apply]
    rfl
  have hp (v : V) : d (r v) + s (q v) = v := by rw [hsq]; abel
  have hqs (x : Fin n → ℂ) : q (s x) = x := by
    obtain ⟨v, rfl⟩ := (show Function.Surjective q from
      φ.surjective.comp (LinearMap.range d).mkQ_surjective) x
    rw [hsq, map_sub, hqd, sub_zero]
  refine ⟨q, s, r, hqs, hrd, hp, hqd, ?_, ?_⟩
  · intro R _ _ idR D Q S
    let T := TensorProduct.map idR r
    have htd (x) : T (D x) = x := by
      induction x using TensorProduct.inductionOn with
      | tmul a v => simp only [T, D, idR, TensorProduct.map_tmul, LinearMap.id_apply, hrd]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have htotal (x) : D (T x) + S (Q x) = x := by
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        simp only [D, T, S, Q, idR, TensorProduct.map_tmul, LinearMap.id_apply,
          ← TensorProduct.tmul_add, hp]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb]
    have hqd' (x) : Q (D x) = 0 := by
      induction x using TensorProduct.inductionOn with
      | tmul a v => simp [Q, D, hqd]
      | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    constructor
    · intro x
      induction x using TensorProduct.inductionOn with
      | tmul a v => simp only [Q, S, idR, TensorProduct.map_tmul, LinearMap.id_apply, hqs]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    · intro v w
      constructor
      · intro hvw
        have hz := htotal (w - v)
        rw [map_sub Q, ← hvw, sub_self, map_zero, add_zero] at hz
        refine ⟨T (w - v), by dsimp only; rw [hz]; abel, ?_⟩
        intro u hu
        rw [← hu, add_sub_cancel_left, htd]
      · rintro ⟨u, rfl, _⟩
        rw [map_add, hqd', add_zero]
  · intro x
    exact ⟨fun t => t • x, continuous_id.smul continuous_const, zero_smul ℂ x, one_smul ℂ x,
      fun _ => rfl⟩

private theorem lagrangian_part : (by
  classical
  exact
    (∀ (V U : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup U] [Module ℂ U]
      (p : Module.Dual ℂ V) (a : U →ₗ[ℂ] V) (b : U →ₗ[ℂ] Module.Dual ℂ V)
      (h : U →ₗ[ℂ] U →ₗ[ℂ] V) (r n : ℕ),
      let D := a.prod b
      let L := LinearMap.range D
      let m := Module.finrank ℂ V
      let cut := Module.finrank ℂ ↥L
      (∀ u v, h u v = h v u) →
      (∀ u v, b u (a v) + p (h u v) = 0) →
      r+n = m → m+m ≤ cut+r+n →
      (∀ x ∈ L, ∀ y ∈ L, x.2 y.1 = y.2 x.1) ∧ cut = m ∧
      (∀ x : V × Module.Dual ℂ V, x ∈ L ↔ ∀ y ∈ L, x.2 y.1 = y.2 x.1) ∧
      (∀ d : ℕ, m+m ≤ d+r → d ≤ cut+n → d = m+n))) := by
  classical
  intro V U _ _ _ _ _ p a b h r n D L m cut hs he hr hc
  have hsym : ∀ x ∈ L, ∀ y ∈ L, x.2 y.1 = y.2 x.1 := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    change b u (a v) = b v (a u)
    rw [eq_neg_of_add_eq_zero_left (he u v),eq_neg_of_add_eq_zero_left (he v u),hs]
  let φ : (V × Module.Dual ℂ V) →ₗ[ℂ] Module.Dual ℂ (V × Module.Dual ℂ V) := LinearMap.mk₂ ℂ (fun x y : (V × Module.Dual ℂ V) => x.2 y.1 - y.2 x.1)
    (by intros; simp; abel) (by intros; simp [mul_sub])
    (by intros; simp; abel) (by intros; simp [mul_sub])
  have hinj : Function.Injective φ := by
    intro x y hxy
    have hh (z : (V × Module.Dual ℂ V)) : x.2 z.1 - z.2 x.1 = y.2 z.1 - z.2 y.1 := DFunLike.congr_fun hxy z
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
      intro f
      rw [map_sub,sub_eq_zero]
      simpa using hh (0,f)
    · exact LinearMap.ext fun v => by simpa using hh (v,0)
  have hiff (x : (V × Module.Dual ℂ V)) : φ x ∈ L.dualAnnihilator ↔ ∀ y ∈ L, x.2 y.1 = y.2 x.1 := by
    rw [Submodule.mem_dualAnnihilator]
    exact forall_congr' fun y => forall_congr' fun _ => sub_eq_zero
  have hle : L.map φ ≤ L.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hiff x).mpr (hsym x hx)
  have hdim : cut = Module.finrank ℂ (L.map φ) :=
    (Submodule.equivMapOfInjective φ hinj L).finrank_eq
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [Module.finrank_prod,Subspace.dual_finrank_eq] at hsum
  change cut + Module.finrank ℂ L.dualAnnihilator = m + m at hsum
  have hbound := Submodule.finrank_mono hle
  have hsame := Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨hsym,by omega,?_,by intros; omega⟩
  intro x
  rw [← hiff,← hsame]
  exact ⟨fun hx => ⟨x,hx,rfl⟩,by
    rintro ⟨y,hy,hxy⟩
    exact hinj hxy ▸ hy⟩

theorem Conjectures.LanglandsBridges.V213Part2NilpotentConeAndRegularBranches : (by
  classical
  exact
    (∀ (V U : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [AddCommGroup U] [Module ℂ U]
      (p : Module.Dual ℂ V) (a : U →ₗ[ℂ] V) (b : U →ₗ[ℂ] Module.Dual ℂ V)
      (h : U →ₗ[ℂ] U →ₗ[ℂ] V) (r n : ℕ),
      let D := a.prod b
      let L := LinearMap.range D
      let m := Module.finrank ℂ V
      let cut := Module.finrank ℂ ↥L
      (∀ u v, h u v = h v u) →
      (∀ u v, b u (a v) + p (h u v) = 0) →
      r+n = m → m+m ≤ cut+r+n →
      (∀ x ∈ L, ∀ y ∈ L, x.2 y.1 = y.2 x.1) ∧ cut = m ∧
      (∀ x : V × Module.Dual ℂ V, x ∈ L ↔ ∀ y ∈ L, x.2 y.1 = y.2 x.1) ∧
      (∀ d : ℕ, m+m ≤ d+r → d ≤ cut+n → d = m+n)) ∧
    ∀ (I : Type) [Fintype I] (g : ℕ) (j e : I → ℕ)
      (U V : Type) [AddCommGroup U] [Module ℂ U]
      [AddCommGroup V] [Module ℂ V] (d : U →ₗ[ℂ] V)
      [FiniteDimensional ℂ (V ⧸ LinearMap.range d)],
      let n := (g-1) * ∑ i, (2*j i+1)*e i
      2 ≤ g → (∀ i, 0 < j i) → Function.Injective d →
      Module.finrank ℂ (V ⧸ LinearMap.range d) =
        ∑ i, (j i*(2*g-2)+(g-1))*e i →
      ∃ (q : V →ₗ[ℂ] (Fin n → ℂ)) (s : (Fin n → ℂ) →ₗ[ℂ] V)
        (r : V →ₗ[ℂ] U),
        (∀ x, q (s x) = x) ∧ (∀ u, r (d u) = u) ∧
        (∀ v, d (r v) + s (q v) = v) ∧ (∀ u, q (d u) = 0) ∧
        (∀ (R : Type) [CommRing R] [Algebra ℂ R],
          let idR := (LinearMap.id : R →ₗ[ℂ] R)
          let D := TensorProduct.map idR d
          let Q := TensorProduct.map idR q
          let S := TensorProduct.map idR s
          (∀ x, Q (S x) = x) ∧
          ∀ (v w : TensorProduct ℂ R V),
            (Q v = Q w ↔ ∃! u : TensorProduct ℂ R U, v + D u = w)) ∧
        (∀ x : Fin n → ℂ, ∃ f : ℂ → Fin n → ℂ,
          Continuous f ∧ f 0 = 0 ∧ f 1 = x ∧ ∀ t, f t = t • x)) := by
  exact ⟨lagrangian_part,tensor_part⟩
