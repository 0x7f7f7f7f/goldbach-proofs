import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.RegularKappaLineProperRetract : (by
  classical
  exact
    ∀ (E Z W : Type) [Field E] [CharZero E] [Group Z] [Fintype Z]
      [AddCommGroup W] [Module E W] [FiniteDimensional E W] (m : ℕ),
      1 ≤ m →
      let J := Fin m → Fin 3875
      ∀ (a : Z →* Module.End E W) (b : Z →* Module.End E (J → W)),
        let T := Submodule.span E {x : Z → W | ∀ g z, x (g*z) = a g (x z)}
        let H := Submodule.span E {x : Z → J → W | ∀ g z, x (g*z) = b g (x z)}
        let V := J → ↥T
        ∃ f : ↥H ≃ₗ[E] V,
          (∀ x j z, (f x j).val z = a z (x.val 1 j)) ∧
          Module.finrank E ↥H = 3875^m * Module.finrank E ↥T ∧
          ∀ (K C S B : Type) [AddCommGroup K] [Module E K]
            [AddCommGroup C] [Module E C] [AddCommGroup S] [Module E S]
            [AddCommGroup B] [Module E B]
            [FiniteDimensional E S] [FiniteDimensional E B]
            (i : K →ₗ[E] ↥H) (p : ↥H →ₗ[E] K) (e : K ≃ₗ[E] C)
            (toOrd : S →ₗ[E] ↥H) (res : ↥H →ₗ[E] B)
            (inc : C →ₗ[E] S) (proj : B →ₗ[E] C),
            Function.LeftInverse p i → Function.Surjective i →
            toOrd.comp inc = i.comp e.symm.toLinearMap →
            proj.comp res = e.toLinearMap.comp p →
            ∃ (r : B →ₗ[E] V) (l : V →ₗ[E] S),
              r.comp res = f.toLinearMap ∧ toOrd.comp l = f.symm.toLinearMap ∧
              (r.comp res).comp (toOrd.comp l) = LinearMap.id ∧
              Function.Injective res ∧ Function.Injective l ∧
              3875^m * Module.finrank E ↥T ≤ Module.finrank E B ∧
              3875^m * Module.finrank E ↥T ≤ Module.finrank E S) := by
  classical
  intro E Z W fe ce gz fz aw mw fw m hm J a b T H V
  have ev {X : Type} [AddCommGroup X] [Module E X] (d : Z →* Module.End E X)
      (y : Z → X) (hy : y ∈ Submodule.span E {x : Z → X | ∀ g z, x (g*z) = d g (x z)})
      (z : Z) : y z = d z (y 1) := by
    induction hy using Submodule.span_induction with
    | mem y hy => simpa using hy z 1
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply,map_add,hx,hy]
    | smul r x _ hx => simp only [Pi.smul_apply,map_smul,hx]
  have orb {X : Type} [AddCommGroup X] [Module E X] (d : Z →* Module.End E X)
      (v : X) : (fun z => d z v) ∈ Submodule.span E {x : Z → X | ∀ g z, x (g*z) = d g (x z)} := by
    apply Submodule.subset_span
    intro g z
    change d (g*z) v = _
    rw [map_mul]
    rfl
  let f : ↥H ≃ₗ[E] V := {
    toFun := fun x j => ⟨_, orb a (x.val 1 j)⟩
    invFun := fun y => ⟨_, orb b (fun j => (y j).val 1)⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext z
      change b z (fun j => a 1 (x.val 1 j)) = x.val z
      rw [map_one]
      exact (ev b _ x.property z).symm
    right_inv := by
      intro y
      funext j
      apply Subtype.ext
      funext z
      change a z (b 1 (fun i => (y i).val 1) j) = (y j).val z
      rw [map_one]
      exact (ev a _ (y j).property z).symm
    map_add' := by
      intro x y
      funext j
      apply Subtype.ext
      funext z
      exact map_add (a z) _ _
    map_smul' := by
      intro c x
      funext j
      apply Subtype.ext
      funext z
      exact map_smul (a z) c _ }
  have dim : Module.finrank E V = 3875^m * Module.finrank E ↥T := by
    unfold V
    rw [Module.finrank_pi_fintype]
    simp [J, Fintype.card_fun]
  refine ⟨f, fun _ _ _ => rfl, f.finrank_eq.trans dim, ?_⟩
  intro K C S B ak kk ac mc as' ms ab mb fs fb i p e toOrd res inc proj lft sur lhs rhs
  have ip : ∀ x, i (p x) = x := by
    intro x
    obtain ⟨y,rfl⟩ := sur x
    rw [lft y]
  let r := f.toLinearMap.comp (i.comp (e.symm.toLinearMap.comp proj))
  let l := inc.comp (e.toLinearMap.comp (p.comp f.symm.toLinearMap))
  have r1 : r.comp res = f.toLinearMap := by
    apply LinearMap.ext
    intro x
    have r2 : proj (res x) = e (p x) := DFunLike.congr_fun rhs x
    change f (i (e.symm (proj (res x)))) = f x
    rw [r2, e.symm_apply_apply,ip]
  have l1 : toOrd.comp l = f.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    change (toOrd.comp inc) (e (p (f.symm x))) = f.symm x
    rw [lhs]
    change i (e.symm (e _)) = _
    rw [e.symm_apply_apply,ip]
  have hr : Function.Injective res := by
    intro x y xy
    apply f.injective
    change f.toLinearMap x = f.toLinearMap y
    rw [← r1]
    simp only [LinearMap.comp_apply,xy]
  have hl : Function.Injective l := by
    intro x y xy
    apply f.symm.injective
    change f.symm.toLinearMap x = f.symm.toLinearMap y
    rw [← l1]
    simp only [LinearMap.comp_apply,xy]
  refine ⟨r,l,r1,l1,?_,hr,hl,?_,?_⟩
  · rw [r1,l1]
    apply LinearMap.ext
    intro x
    exact f.apply_symm_apply x
  · rw [← dim, ← f.finrank_eq]
    exact LinearMap.finrank_le_finrank_of_injective hr
  · rw [← dim]
    exact LinearMap.finrank_le_finrank_of_injective hl
