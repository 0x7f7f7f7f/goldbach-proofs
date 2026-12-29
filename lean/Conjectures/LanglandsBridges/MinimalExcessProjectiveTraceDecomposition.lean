import Mathlib

theorem Conjectures.LanglandsBridges.MinimalExcessProjectiveTraceDecomposition : (
by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E]
      (B A : Type) [AddCommGroup B] [Module E B] [FiniteDimensional E B]
      [AddCommGroup A] [Module E A] (N : A →ₗ[E] E)
      (k e M x : ℕ), M = e + k → M + 1 ≤ e + x → N ≠ 0 →
      k + 1 ≤ x ∧
      (x = k+1 →
        ∀ (J : Type) [Fintype J] [DecidableEq J]
          (C D Z Y T : Type)
          [AddCommGroup C] [Module E C] [AddCommGroup D] [Module E D]
          [AddCommGroup Z] [Module E Z] [AddCommGroup Y] [Module E Y]
          [AddCommGroup T] [Module E T] [Subsingleton T]
          (f : A →ₗ[E] C) (tr : A →ₗ[E] (J → E))
          (l : C →ₗ[E] Z) (w : (J → E) →ₗ[E] Z)
          (d : D ≃ₗ[E] Y) (r : D →ₗ[E] B) (diff : T →ₗ[E] Y)
          (s : B →ₗ[E] C →ₗ[E] D) (t : B →ₗ[E] Z →ₗ[E] Y)
          (p : B →ₗ[E] (J → E) →ₗ[E] T)
          (v : B →ₗ[E] (J → E) →ₗ[E] Y),
          l.comp f = w.comp tr →
          (∀ b a, r (s b (f a)) = (N a) • b) →
          (∀ b a, d (s b a) = t b (l a)) →
          (∀ b a, diff (p b a) = (2 : E) • v b a + (2 : E) • t b (w a)) →
          ∀ (V G H : J → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module E (V j)]
            [∀ j, FiniteDimensional E (V j)] [∀ j, Group (G j)] [∀ j, Group (H j)]
            (π : ∀ j, G j →* H j) (act : ∀ j, H j →* Module.End E (V j))
            (a : ∀ j, B →ₗ[E] V j) (c : ∀ j, V j →ₗ[E] Y),
            let split := fun (j : J) {U : Type} [Group U]
              (ρ : U →* Module.End E (V j)) (n : ℕ) =>
              ∃ (i : (Fin n → E) →ₗ[E] V j) (q : V j →ₗ[E] (Fin n → E)),
                Function.LeftInverse q i ∧ (∀ g z, ρ g (i z) = i z) ∧
                (∀ g z, q (ρ g z) = q z)
            (∀ j, Function.Surjective (π j)) →
            (∀ j g b, act j (π j g) (a j b) = a j b) →
            (∀ j g z, c j (act j (π j g) z) = c j z) →
            (∀ j b, v b (Pi.single j 1) = c j (a j b)) →
            ∃ (rank : J → ℕ) (R : J → Module.End E B),
              (∀ j, IsGreatest {n | split j (act j) n} (rank j) ∧
                IsGreatest {n | split j ((act j).comp (π j)) n} (rank j) ∧
                Module.finrank E ↥(LinearMap.range (R j)) ≤ rank j) ∧
              (∀ α, (N α) • (1 : Module.End E B) =
                ∑ j, (tr α j) • R j) ∧
              Module.finrank E B ≤ ∑ j, rank j)
) := by
  classical
  intro E _ _ B A _ _ _ _ _ N k e M x hM hx hn
  refine ⟨by omega,?_⟩
  intro _ J _ _ C D Z Y T _ _ _ _ _ _ _ _ _ _ _ f tr l w d r diff s t p v he hr hd heq
    V G H _ _ _ _ _ π act a c split hπ ha hc hv
  let q (j : J) := (-r).comp (d.symm.toLinearMap.comp (c j))
  let R (j : J) := (q j).comp (a j)
  have identity (α) : (N α) • (1 : Module.End E B) = ∑ j, (tr α j) • R j := by
    ext b
    have hw : l (f α) = w (tr α) := DFunLike.congr_fun he α
    have h := heq b (tr α)
    rw [Subsingleton.elim (p b (tr α)) 0,map_zero,← smul_add] at h
    have ht : d (s b (f α)) = -v b (tr α) := by
      rw [hd,hw]
      exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))
    have hit : (N α) • b = (-r) (d.symm (v b (tr α))) := by
      rw [←hr,←neg_eq_iff_eq_neg.mpr ht,map_neg,LinearEquiv.symm_apply_apply,LinearMap.neg_apply,map_neg,neg_neg]
    have form : tr α = ∑ j, tr α j • (Pi.single j 1 : J → E) := by
      funext i
      rw [Finset.sum_apply]
      simpa only [← Pi.single_smul',smul_eq_mul,mul_one] using
        (Fintype.sum_pi_single (M := fun _ : J => E) i (tr α)).symm
    rw [LinearMap.smul_apply, one_apply_eq_self,hit]
    conv_lhs => rw [form]
    simp only [map_sum, map_smul, hv, LinearMap.sum_apply,LinearMap.smul_apply,R,q,
      LinearMap.comp_apply,LinearEquiv.coe_coe]
  have cap (j : J) : ∃ n, IsGreatest {n | split j (act j) n} n ∧
        IsGreatest {n | split j ((act j).comp (π j)) n} n ∧
        Module.finrank E ↥(LinearMap.range (R j)) ≤ n := by
    have ofπ (n) : split j ((act j).comp (π j)) n ↔ split j (act j) n := by
      constructor
      · rintro ⟨i,z,hi,hi',hz⟩
        refine ⟨i,z,hi,?_,?_⟩
        · intro h;obtain ⟨g,rfl⟩ := hπ j h;exact hi' g
        · intro h;obtain ⟨g,rfl⟩ := hπ j h;exact hz g
      · rintro ⟨i,z,hi,hi',hz⟩
        exact ⟨i,z,hi,fun g => hi' (π j g),fun g => hz (π j g)⟩
    let U := LinearMap.range (R j)
    let n := Module.finrank E ↥U
    have witness : split j (act j) n := by
      apply (ofπ n).mp
      let h : (Fin n → E) ≃ₗ[E] ↥U := LinearEquiv.ofFinrankEq _ _ (by
        rw [Module.finrank_pi,Fintype.card_fin])
      obtain ⟨i,hi⟩ := (R j).rangeRestrict.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (by
          rintro ⟨_,b,rfl⟩
          exact ⟨b,rfl⟩))
      obtain ⟨z,hz⟩ := U.subtype.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr U.subtype_injective)
      refine ⟨(a j).comp (i.comp h.toLinearMap),h.symm.toLinearMap.comp (z.comp (q j)),?_,?_,?_⟩
      · intro x
        have h1 : R j (i (h x)) = U.subtype (h x) :=
          congrArg Subtype.val (DFunLike.congr_fun hi (h x))
        have h2 : z (U.subtype (h x)) = h x := DFunLike.congr_fun hz _
        change h.symm (z (R j (i (h x)))) = x
        rw [h1,h2,LinearEquiv.symm_apply_apply]
      · intro g x
        exact ha j g _
      · intro g x
        simp only [q,MonoidHom.comp_apply,LinearMap.comp_apply,hc]
    have upper (z) (hz : split j (act j) z) : z ≤ Module.finrank E (V j) := by
      obtain ⟨i,t,hi,_⟩ := hz
      simpa only [Module.finrank_pi,Fintype.card_fin] using
        LinearMap.finrank_le_finrank_of_injective hi.injective
    let bound := Module.finrank E (V j)
    let best := Nat.findGreatest (split j (act j)) bound
    have top : split j (act j) best := Nat.findGreatest_spec (upper n witness) witness
    have max (z) (h : split j (act j) z) : z ≤ best := Nat.le_findGreatest (upper z h) h
    exact ⟨best,⟨top,fun {x} h => max x h⟩,⟨(ofπ best).mpr top,
      fun {x} h => max x ((ofπ x).mp h)⟩,max n witness⟩
  choose rank h using cap
  refine ⟨rank,R,h,identity,?_⟩
  let F : B →ₗ[E] ((j : J) → ↥(LinearMap.range (R j))) :=
    LinearMap.pi fun j => (R j).rangeRestrict
  obtain ⟨α,hα⟩ : ∃ x, N x ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext hz)
  have inj : Function.Injective F := by
    intro a b e
    apply smul_right_injective _ hα
    change ((N α) • (1 : Module.End E B)) a = ((N α) • (1 : Module.End E B)) b
    rw [identity,LinearMap.sum_apply,LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply,LinearMap.smul_apply]
    exact congrArg (fun x => tr α j • x) (congrArg Subtype.val (congrFun e j))
  apply (LinearMap.finrank_le_finrank_of_injective inj).trans
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_le_sum fun j _ => (h j).2.2
