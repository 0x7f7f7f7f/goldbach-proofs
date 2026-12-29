import Mathlib

theorem Conjectures.LanglandsBridges.E8SupportedCrossingNullAndHighestScalar : (by
  classical
  exact
    ∀ (E A B U V W T Z : Type) [Field E] [CharZero E]
      [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B]
      [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
      [AddCommGroup W] [Module E W] [AddCommGroup T] [Module E T]
      [AddCommGroup Z] [Module E Z]
      (d : A →ₗ[E] B) (δ : U →ₗ[E] V) (r : A →ₗ[E] U) (s : B →ₗ[E] V)
      (q : (B × U) →ₗ[E] Z) (push : Z →ₗ[E] Module.End E W)
      (m : ℕ) (cup : ℕ → B) (path : Fin m → U) (gy : Fin m → Z),
      let I := Fin 8
      let L := I → ℤ
      let ct := fun x : L =>
        (![2*x 0-x 1-x 2-x 4, 2*x 1-x 0, 2*x 2-x 0-x 3, 2*x 3-x 2,
          2*x 4-x 0-x 5, 2*x 5-x 4-x 6, 2*x 6-x 5-x 7, 2*x 7-x 6] : L)
      let dot := fun x y : L => ∑ i, ct x i * y i
      let nu : L := ![10,5,7,4,8,6,4,2]
      let h := fun z : A => r z + ∑ i, path i
      δ.comp r = s.comp d →
      (∀ z, q (d z, r z) = 0) →
      (∃ z, d z = cup 0) →
      (∀ i : Fin m, δ (path i) = s (cup (i.val+1) - cup i.val) ∧
        q (cup (i.val+1) - cup i.val, path i) = -gy i) →
      ∀ (ρ : Fin m → L) (σ : L) (v : T →ₗ[E] W)
        (H : Fin m → I → Module.End E W) (K : I → Module.End E W)
        (P N : Fin m → Fin 120 → Module.End E W)
        (p n : Fin 120 → Module.End E W),
        (∀ i, push (gy i) =
          (∑ j, (H i j).comp (K j)) +
            ∑ b, ((N i b).comp (p b) + (n b).comp (P i b))) →
        (∀ i j t, H i j (v t) = (ct (ρ i) j : E) • v t) →
        (∀ j t, K j (v t) = (σ j : E) • v t) →
        (∀ i b t, P i b (v t) = 0) → (∀ b t, p b (v t) = 0) →
        ∃ C : Z, C = -(∑ i, gy i) ∧
          (∃ u, δ u = s (cup m) ∧ q (cup m, u) = C) ∧
          (∀ z, d z = cup 0 → δ (h z) = s (cup m) ∧ q (cup m, h z) = C) ∧
          (∀ t, push C (v t) = (-(dot (∑ i, ρ i) σ : E)) • v t) ∧
          (∀ l : ℕ, (∑ i, ρ i) = l • nu → σ = nu → ∀ t,
            push C (v t) = (-4*(l : E)) • v t)) := by
  classical
  intro E A B U V W T Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    d δ r s q push m cup path gy I L ct dot nu h hδ hq0 hz hpath ρ σ v H K P N p n hp hH hK hP hp0
  let C : Z := -(∑ i, gy i)
  have htel (k : ℕ) : (∑ i : Fin k, (cup (i.val+1) - cup i.val)) = cup k - cup 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      abel
  have hz' (z : A) (hz : d z = cup 0) : δ (h z) = s (cup m) ∧ q (cup m, h z) = C := by
    constructor
    · have hr : δ (r z) = s (d z) := DFunLike.congr_fun hδ z
      change δ (r z + ∑ i, path i) = s (cup m)
      rw [map_add, map_sum, hr, hz]
      simp_rw [fun i => (hpath i).1]
      rw [← map_sum, ← map_add, htel]
      congr 1
      abel
    · have he : (cup m, h z) = (d z, r z) + ∑ i : Fin m, (cup (i.val+1)-cup i.val, path i) := by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.fst_sum, hz, htel]
          abel
        · simp [h, Prod.snd_sum]
      rw [he, map_add, map_sum, hq0, zero_add]
      simp_rw [fun i => (hpath i).2]
      rw [Finset.sum_neg_distrib]
  let ctA : L →+ L :=
    { toFun := ct
      map_zero' := by funext j; fin_cases j <;> rfl
      map_add' := by
        intro x y
        funext j
        change ct (x+y) j = ct x j + ct y j
        change Fin 8 at j
        have hxy (i : I) : (x+y) i = x i + y i := rfl
        fin_cases j <;> simp [ct, hxy] <;> ring }
  have hct (j : I) : ct (∑ i, ρ i) j = ∑ i, ct (ρ i) j := by
    have hh : ct (∑ i, ρ i) = ∑ i, ct (ρ i) := map_sum ctA ρ Finset.univ
    rw [hh, Finset.sum_apply]
  have hdotSum : dot (∑ i, ρ i) σ = ∑ i, dot (ρ i) σ := by
    change (∑ j, ct (∑ i, ρ i) j * σ j) = ∑ i, ∑ j, ct (ρ i) j * σ j
    simp_rw [hct, Finset.sum_mul]
    exact Finset.sum_comm
  have hstep (i : Fin m) (t : T) : push (gy i) (v t) = (dot (ρ i) σ : E) • v t := by
    calc push (gy i) (v t) = ∑ j, ((ct (ρ i) j : E) * (σ j : E)) • v t := by
          rw [hp]
          simp [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, hK, hH, hP, hp0,
            smul_smul, mul_comm]
          rfl
      _ = _ := by rw [← Finset.sum_smul]; simp only [dot, Int.cast_sum, Int.cast_mul]
  have hpush (t : T) : push C (v t) = (-(dot (∑ i, ρ i) σ : E)) • v t := by
    change push (-(∑ i, gy i)) (v t) = _
    rw [map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply]
    simp_rw [hstep]
    rw [← Finset.sum_smul, ← neg_smul, ← Int.cast_sum, ← hdotSum]
  have hnu : dot nu nu = 4 := by norm_num [dot, ct, nu, Fin.sum_univ_succ]
  have hsmul (l : ℕ) : dot (l • nu) nu = (l : ℤ) * 4 := by
    have hc : ct (l • nu) = l • ct nu := map_nsmul ctA l nu
    change (∑ j, ct (l • nu) j * nu j) = _
    rw [hc]
    simp only [Pi.smul_apply, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    change (l : ℤ) * dot nu nu = _
    rw [hnu]
  refine ⟨C, rfl, ?_, hz', hpush, ?_⟩
  · obtain ⟨z, hz⟩ := hz
    exact ⟨h z, hz' z hz⟩
  · intro l hρ hσ t
    rw [hpush, hρ, hσ, hsmul]
    push_cast
    congr 1
    ring
