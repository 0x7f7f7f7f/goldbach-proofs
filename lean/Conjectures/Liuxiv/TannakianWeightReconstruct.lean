import Mathlib

namespace TannakianWeight

noncomputable def diagEquiv {k : Type} [Field k] {r : ℕ}
    (t : Multiplicative (Fin r → ℤ) →* kˣ) (I : Type) (a : I → Fin r → ℤ) :
    (I → k) ≃ₗ[k] (I → k) :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (t (Multiplicative.ofAdd (a i)))

theorem diagEquiv_apply {k : Type} [Field k] {r : ℕ}
    (t : Multiplicative (Fin r → ℤ) →* kˣ) (I : Type) (a : I → Fin r → ℤ) (v : I → k) (i : I) :
    diagEquiv t I a v i = (t (Multiplicative.ofAdd (a i)) : k) * v i := rfl

theorem linmap_coord {k : Type} [Field k] {I J : Type} [Fintype I] [DecidableEq I]
    (u : (I → k) →ₗ[k] (J → k)) (v : I → k) (j : J) :
    u v j = ∑ i, v i * u (Pi.single i 1) j := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : k) : I → k) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    apply Finset.sum_congr rfl
    intro i _
    funext j'
    by_cases h : j' = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]

theorem sep_char (k : Type) [Field k] [Infinite k] (r : ℕ) (x μ : Fin r → ℤ) (h : x ≠ μ) :
    ∃ t : Multiplicative (Fin r → ℤ) →* kˣ,
      t (Multiplicative.ofAdd x) ≠ t (Multiplicative.ofAdd μ) := by
  classical
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h
  have hn : x l - μ l ≠ 0 := sub_ne_zero.2 hl
  have hNpos : 0 < (x l - μ l).natAbs := Int.natAbs_pos.2 hn
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    (insert (0 : k) (Polynomial.nthRoots (x l - μ l).natAbs (1 : k)).toFinset)
  have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0]; exact Finset.mem_insert_self _ _)
  have hyN : y ^ (x l - μ l).natAbs ≠ 1 := by
    intro h1
    apply hy
    apply Finset.mem_insert_of_mem
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hNpos]
    exact h1
  let c : kˣ := Units.mk0 y hy0
  let t : Multiplicative (Fin r → ℤ) →* kˣ :=
    MonoidHom.mk' (fun z => c ^ (Multiplicative.toAdd z l)) (fun z w => by
      rw [toAdd_mul, Pi.add_apply, zpow_add])
  refine ⟨t, fun heq => ?_⟩
  have h2 : c ^ (x l) = c ^ (μ l) := heq
  have h3 : c ^ (x l - μ l) = 1 := by
    rw [zpow_sub, h2, mul_inv_cancel]
  have h4 : c ^ (x l - μ l).natAbs = 1 := by
    rcases Int.natAbs_eq (x l - μ l) with h5 | h5
    · rw [h5, zpow_natCast] at h3
      exact h3
    · rw [h5, zpow_neg, zpow_natCast, inv_eq_one] at h3
      exact h3
  apply hyN
  have h6 := congrArg Units.val h4
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h6
  exact h6

end TannakianWeight

theorem Conjectures.Liuxiv.TannakianWeightReconstruct : (∀ (k : Type) [Field k] [Infinite k] (r : ℕ),
  letI : ∀ I : Type, DecidableEq I := fun _ => Classical.typeDecidableEq _
  let X := Fin r → ℤ
  let T := Multiplicative X →* kˣ
  let F := ∀ (I : Type) [Fintype I], (I → X) → (I → k) ≃ₗ[k] (I → k)
  let tensor := fun A : F =>
    (∀ (I J : Type) [Fintype I] [Fintype J] (a : I → X) (b : J → X)
      (u : (I → k) →ₗ[k] (J → k)),
      (∀ i j, a i ≠ b j → u (Pi.single i 1) j = 0) →
      ∀ v, A J b (u v) = u (A I a v)) ∧
    (∀ (I J : Type) [Fintype I] [Fintype J] (a : I → X) (b : J → X)
      (v : I → k) (w : J → k) (i : I) (j : J),
      A (I × J) (fun p => a p.1 + b p.2) (fun p => v p.1 * w p.2) (i,j) =
        A I a v i * A J b w j)
  let diag := fun (A : F) (t : T) => ∀ (I : Type) [Fintype I] (a : I → X) v i,
    A I a v i = (t (Multiplicative.ofAdd (a i)) : k) * v i
  (∀ A, tensor A → ∃! t, diag A t) ∧
  (∀ t, ∃! A, tensor A ∧ diag A t) ∧
  ∀ (I : Type) [Fintype I] (a : I → X) (μ : X),
    let W := ⨅ (t : T) (A : F) (_ : tensor A) (_ : diag A t),
      LinearMap.ker ((A I a).toLinearMap -
        (t (Multiplicative.ofAdd μ) : k) • (LinearMap.id : Module.End k (I → k)))
    Module.finrank k W = Nat.card {i // a i = μ}) := by
  intro k _ _ r X T F tensor diag
  classical
  let Adiag : T → F := fun t I _ a => TannakianWeight.diagEquiv t I a
  have hAdiag_apply : ∀ (t : T) (I : Type) [Fintype I] (a : I → X) (v : I → k) (i : I),
      Adiag t I a v i = (t (Multiplicative.ofAdd (a i)) : k) * v i := by
    intro t I _ a v i
    rfl
  have hAt : ∀ t : T, tensor (Adiag t) ∧ diag (Adiag t) t := by
    intro t
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro I J _ _ a b u hdeg v
      funext j
      rw [hAdiag_apply, TannakianWeight.linmap_coord u v j,
        TannakianWeight.linmap_coord u (Adiag t I a v) j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hAdiag_apply]
      by_cases hab : a i = b j
      · rw [hab]
        ring
      · have h0 : u (Pi.single i 1) j = 0 := hdeg i j hab
        rw [h0]
        ring
    · intro I J _ _ a b v w i j
      simp only [hAdiag_apply, ofAdd_add, map_mul, Units.val_mul]
      ring
    · intro I _ a v i
      exact hAdiag_apply t I a v i
  have partA : ∀ A : F, tensor A → ∃! t, diag A t := by
    intro A hA
    obtain ⟨hnat, hten⟩ := hA
    have hdiag0 : ∀ (I : Type) [Fintype I] (a : I → X) (v : I → k) (i : I),
        A I a v i = A Unit (fun _ => a i) (fun _ => 1) () * v i := by
      intro I _ a v i
      have h1 := hnat I Unit a (fun _ => a i) (LinearMap.funLeft k k (fun _ : Unit => i))
        (by
          intro i' j h
          show (Pi.single i' (1 : k) : I → k) i = 0
          exact Pi.single_eq_of_ne (fun h' => h (congrArg a h'.symm)) 1) v
      have h2 := congrFun h1 ()
      have h3 : (LinearMap.funLeft k k (fun _ : Unit => i)) v = v i • (fun _ : Unit => (1 : k)) := by
        funext u
        simp [LinearMap.funLeft_apply]
      rw [h3, map_smul, Pi.smul_apply, smul_eq_mul] at h2
      rw [mul_comm]
      exact h2.symm
    have hmul : ∀ x y : X, A Unit (fun _ => x + y) (fun _ => 1) () =
        A Unit (fun _ => x) (fun _ => 1) () * A Unit (fun _ => y) (fun _ => 1) () := by
      intro x y
      have h1 := hten Unit Unit (fun _ => x) (fun _ => y) (fun _ => (1 : k)) (fun _ => (1 : k)) () ()
      simp only [mul_one] at h1
      have h2 := hnat (Unit × Unit) Unit (fun _ => x + y) (fun _ => x + y)
        (LinearMap.funLeft k k (fun _ : Unit => ((), ()))) (fun _ _ h => absurd rfl h)
        (fun _ => (1 : k))
      have h4 : (LinearMap.funLeft k k (fun _ : Unit => ((), ()))) (fun _ : Unit × Unit => (1 : k)) =
          fun _ => 1 := by
        funext u
        rfl
      rw [h4] at h2
      have h3 := congrFun h2 ()
      rw [h3]
      exact h1
    have hne : ∀ x : X, A Unit (fun _ => x) (fun _ => (1 : k)) () ≠ 0 := by
      intro x h
      have h5 : A Unit (fun _ => x) (fun _ => (1 : k)) = A Unit (fun _ => x) 0 := by
        rw [map_zero]
        funext u
        exact h
      have h6 := (A Unit (fun _ => x)).injective h5
      have h7 := congrFun h6 ()
      exact one_ne_zero h7
    let t : T := MonoidHom.mk'
      (fun y => Units.mk0 (A Unit (fun _ => Multiplicative.toAdd y) (fun _ => 1) ()) (hne _))
      (fun y z => by
        apply Units.ext
        simp only [Units.val_mul, Units.val_mk0, toAdd_mul]
        exact hmul _ _)
    refine ⟨t, ?_, ?_⟩
    · intro I _ a v i
      exact (hdiag0 I a v i).trans rfl
    · intro t' ht'
      apply MonoidHom.ext
      intro y
      apply Units.ext
      have h1 := ht' Unit (fun _ => Multiplicative.toAdd y) (fun _ => 1) ()
      simp only [ofAdd_toAdd, mul_one] at h1
      exact h1.symm.trans rfl
  have partB : ∀ t : T, ∃! A, tensor A ∧ diag A t := by
    intro t
    refine ⟨Adiag t, hAt t, ?_⟩
    rintro A' ⟨_, hd⟩
    funext I inst a
    apply LinearEquiv.ext
    intro v
    funext i
    rw [hd I a v i]
    exact (hAdiag_apply t I a v i).symm
  refine ⟨partA, partB, ?_⟩
  intro I _ a μ W
  let E : ({i // a i = μ} → k) →ₗ[k] (I → k) :=
    { toFun := fun w i => if h : a i = μ then w ⟨i, h⟩ else 0
      map_add' := by
        intro w w'
        funext i
        by_cases h : a i = μ <;> simp [h]
      map_smul' := by
        intro c w
        funext i
        by_cases h : a i = μ <;> simp [h] }
  have hE : ∀ w i, E w i = if h : a i = μ then w ⟨i, h⟩ else 0 := fun _ _ => rfl
  have hEinj : Function.Injective E := by
    intro w w' hww
    funext ⟨i, h⟩
    have h1 := congrFun hww i
    simp only [hE, h] at h1
    exact h1
  have hW : W = LinearMap.range E := by
    apply le_antisymm
    · intro v hv
      refine ⟨fun j => v j.1, ?_⟩
      funext i
      rw [hE]
      by_cases h : a i = μ
      · simp [h]
      · simp only [h]
        obtain ⟨t, ht⟩ := TannakianWeight.sep_char k r (a i) μ h
        have hv' := hv
        simp only [W, Submodule.mem_iInf] at hv'
        have h1 := hv' t (Adiag t) (hAt t).1 (hAt t).2
        rw [LinearMap.mem_ker] at h1
        have h2 := congrFun h1 i
        simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
          LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hAdiag_apply] at h2
        have h3 : ((t (Multiplicative.ofAdd (a i)) : k) - (t (Multiplicative.ofAdd μ) : k)) * v i = 0 := by
          rw [sub_mul]
          exact h2
        have h4 : (t (Multiplicative.ofAdd (a i)) : k) - (t (Multiplicative.ofAdd μ) : k) ≠ 0 := by
          intro h5
          exact ht (Units.ext (sub_eq_zero.1 h5))
        exact ((mul_eq_zero.1 h3).resolve_left h4).symm
    · intro v hv
      obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
      simp only [W, Submodule.mem_iInf]
      intro t A hA hd
      rw [LinearMap.mem_ker]
      funext i
      simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
        LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hd I a (E w) i, hE]
      by_cases h : a i = μ
      · have ht : (t (Multiplicative.ofAdd (a i)) : k) = t (Multiplicative.ofAdd μ) := by
          rw [h]
        rw [ht, sub_self]
      · simp [h]
  rw [hW, LinearMap.finrank_range_of_inj hEinj, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]
