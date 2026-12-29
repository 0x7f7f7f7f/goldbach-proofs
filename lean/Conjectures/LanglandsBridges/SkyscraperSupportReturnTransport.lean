import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Pi

theorem Conjectures.LanglandsBridges.SkyscraperSupportReturnTransport : (by
  classical
  exact
    ∀ (p m t : ℕ) [Fact p.Prime], p ≠ 2 → 0 < m →
      let E := AlgebraicClosure (Padic p)
      let I := Fin m
      let T := Fin t → E
      let N := Matrix (Fin 27) (Fin 27) E
      let V := Fin t → N
      let S := Submodule E N
      let pure := fun (u : T) (a : N) => fun j => u j • a
      let span := fun Q : S =>
        Submodule.span E {v : V | ∃ (u : T) (a : N), a ∈ Q ∧ v = pure u a}
      ∀ (σ : Equiv.Perm I) (swap : I → Bool) (P : I → Nˣ) (D : I → S)
        (f : I → T ≃ₗ[E] T) (F : I → V ≃ₗ[E] V),
        let g := fun (i : I) (x : N) =>
          (P i : N) * (if swap i then x.transpose else x) * (((P i)⁻¹ : Nˣ) : N)
        (∀ i u x, F i (pure u x) = pure (f i u) (g i x)) →
        (∀ i, Module.finrank E ↥(D i) = 78) →
        (∀ i (x : N), x ∈ D i → x.trace = 0 ∧ g i x ∈ D (σ i)) →
        (∀ i (x : N), x ∈ D i → (∀ y ∈ D i, (x * y).trace = 0) → x = 0) →
        ∀ L : I → S, (∀ i (x : N), (x ∈ L i ↔ x.trace = 0 ∧
          ∀ y ∈ D i, (x * y).trace = 0)) →
        let W := fun (i : I) (b : Bool) => span (if b then D i else L i)
        ∀ (a c o : I → Bool → ℕ)
          (supp : ∀ i b, (Fin (a i b) → E) →ₗ[E] V)
          (res : ∀ i b, V →ₗ[E] (Fin (c i b) → E))
          (push : ∀ i b, (Fin (o i b) → E) →ₗ[E] V)
          (lift : ∀ i b, ↥(W i b) →ₗ[E] (Fin (o i b) → E)),
          (∀ i b, LinearMap.range (supp i b) = LinearMap.ker (res i b)) →
          (∀ i b x, res i b (push i b x) = 0) →
          (∀ i b x, push i b (lift i b x) = x.val) →
          (∀ i, Module.finrank E ↥(L i) = 650) ∧
          (∀ i, Set.BijOn (g i) (D i : Set N) (D (σ i) : Set N) ∧
            Set.BijOn (g i) (L i : Set N) (L (σ i) : Set N)) ∧
          (∀ i b, W i b ≤ LinearMap.range (supp i b) ∧
            Set.BijOn (F i) (W i b : Set V) (W (σ i) b : Set V))) := by
  classical
  intro p m t _ _ _ E I T N V S pure span σ swap P D f F g hF hDdim hDmap hDnd L hL W a c o supp res push lift hsr hrp hpl
  have hNdim : Module.finrank E N = 729 := by
    change Module.finrank E (Fin 27 → Fin 27 → E) = 729
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card]
  let trLin : N →ₗ[E] E := Matrix.traceLinearMap (Fin 27) E E
  let N0 : S := LinearMap.ker trLin
  have htr_surj : Function.Surjective trLin := by
    intro c
    let e0 : N := Matrix.of fun i j => if i = 0 ∧ j = 0 then c else 0
    refine ⟨e0, ?_⟩
    change ∑ i : Fin 27, e0 i i = c
    rw [Finset.sum_eq_single (0 : Fin 27)]
    · simp [e0]
    · intro b _ hb; simp [e0, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hN0dim : Module.finrank E ↥N0 = 728 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker trLin
    rw [LinearMap.range_eq_top.mpr htr_surj, finrank_top, Module.finrank_self, hNdim] at hrn
    dsimp only [N0]
    omega
  have hLdim : ∀ i : I, Module.finrank E ↥(L i) = 650 := by
    intro i
    let φ : ↥N0 →ₗ[E] (↥(D i) →ₗ[E] E) :=
      { toFun := fun x =>
          { toFun := fun y => (x.1 * y.1).trace
            map_add' := fun y1 y2 => by
              change trLin (x.1 * (y1.1 + y2.1)) = trLin (x.1 * y1.1) + trLin (x.1 * y2.1)
              rw [mul_add, map_add]
            map_smul' := fun r y => by
              change trLin (x.1 * (r • y.1)) = r • trLin (x.1 * y.1)
              rw [mul_smul_comm, map_smul] }
        map_add' := fun x1 x2 => by
          ext y
          change trLin ((x1.1 + x2.1) * y.1) = trLin (x1.1 * y.1) + trLin (x2.1 * y.1)
          rw [add_mul, map_add]
        map_smul' := fun r x => by
          ext y
          change trLin ((r • x.1) * y.1) = r • trLin (x.1 * y.1)
          rw [smul_mul_assoc, map_smul] }
    let ψ : ↥(D i) →ₗ[E] (↥(D i) →ₗ[E] E) :=
      { toFun := fun x => φ ⟨x.1, (hDmap i x.1 x.2).1⟩
        map_add' := fun x1 x2 => by
          ext y
          change trLin ((x1.1 + x2.1) * y.1) = trLin (x1.1 * y.1) + trLin (x2.1 * y.1)
          rw [add_mul, map_add]
        map_smul' := fun r x => by
          ext y
          change trLin ((r • x.1) * y.1) = r • trLin (x.1 * y.1)
          rw [smul_mul_assoc, map_smul] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      apply hDnd i x.1 x.2
      intro y hy
      have := LinearMap.congr_fun hx ⟨y, hy⟩
      simpa [ψ, φ] using this
    have hdual_dim : Module.finrank E (↥(D i) →ₗ[E] E) = 78 := by
      let b := Module.finBasisOfFinrankEq E ↥(D i) (hDdim i)
      let eD : (↥(D i) →ₗ[E] E) ≃ₗ[E] (Fin 78 → E) :=
        { toFun := fun l j => l (b j)
          invFun := b.constr E
          left_inv := fun l => b.ext fun j => b.constr_basis E (fun j => l (b j)) j
          right_inv := fun v => funext fun j => b.constr_basis E v j
          map_add' := fun l1 l2 => rfl
          map_smul' := fun r l => rfl }
      rw [eD.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hψ_surj : Function.Surjective ψ := by
      have hr : LinearMap.range ψ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj hψ_inj, hDdim i, hdual_dim])
      exact LinearMap.range_eq_top.mp hr
    have hφ_surj : Function.Surjective φ := by
      intro l
      obtain ⟨x, hx⟩ := hψ_surj l
      exact ⟨⟨x.1, (hDmap i x.1 x.2).1⟩, hx⟩
    have hker_dim : Module.finrank E ↥(LinearMap.ker φ) = 650 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, hdual_dim, hN0dim] at hrn
      omega
    let eL : ↥(L i) ≃ₗ[E] ↥(LinearMap.ker φ) :=
      { toFun := fun x =>
          ⟨⟨x.1, (hL i x.1).mp x.2 |>.1⟩, by
            rw [LinearMap.mem_ker]
            ext y
            exact ((hL i x.1).mp x.2).2 y.1 y.2⟩
        invFun := fun z =>
          ⟨z.1.1, (hL i z.1.1).mpr ⟨z.1.2, fun y hy =>
            LinearMap.congr_fun (LinearMap.mem_ker.mp z.2) ⟨y, hy⟩⟩⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun z => Subtype.ext (Subtype.ext rfl)
        map_add' := fun x1 x2 => rfl
        map_smul' := fun r x => rfl }
    rw [eL.finrank_eq, hker_dim]
  let gLin : ∀ i : I, N ≃ₗ[E] N := fun i =>
    { toFun := g i
      invFun := fun y =>
        let z := (((P i)⁻¹ : Nˣ) : N) * y * (P i : N)
        if swap i then z.transpose else z
      left_inv := fun x => by
        dsimp only [g]
        cases swap i
        · simp only [Bool.false_eq_true, ite_false]
          calc (((P i)⁻¹ : Nˣ) : N) * ((P i : N) * x * (((P i)⁻¹ : Nˣ) : N)) * (P i : N)
              = ((((P i)⁻¹ : Nˣ) : N) * (P i : N)) * x * ((((P i)⁻¹ : Nˣ) : N) * (P i : N)) := by simp only [mul_assoc]
            _ = x := by rw [Units.inv_mul, one_mul, mul_one]
        · simp only [ite_true]
          have h1 : (((P i)⁻¹ : Nˣ) : N) * ((P i : N) * x.transpose * (((P i)⁻¹ : Nˣ) : N)) * (P i : N) = x.transpose :=
            calc (((P i)⁻¹ : Nˣ) : N) * ((P i : N) * x.transpose * (((P i)⁻¹ : Nˣ) : N)) * (P i : N)
                = ((((P i)⁻¹ : Nˣ) : N) * (P i : N)) * x.transpose * ((((P i)⁻¹ : Nˣ) : N) * (P i : N)) := by simp only [mul_assoc]
              _ = x.transpose := by rw [Units.inv_mul, one_mul, mul_one]
          rw [h1, Matrix.transpose_transpose]
      right_inv := fun y => by
        dsimp only [g]
        cases swap i
        · simp only [Bool.false_eq_true, ite_false]
          calc (P i : N) * ((((P i)⁻¹ : Nˣ) : N) * y * (P i : N)) * (((P i)⁻¹ : Nˣ) : N)
              = ((P i : N) * (((P i)⁻¹ : Nˣ) : N)) * y * ((P i : N) * (((P i)⁻¹ : Nˣ) : N)) := by simp only [mul_assoc]
            _ = y := by rw [Units.mul_inv, one_mul, mul_one]
        · simp only [ite_true, Matrix.transpose_transpose]
          calc (P i : N) * ((((P i)⁻¹ : Nˣ) : N) * y * (P i : N)) * (((P i)⁻¹ : Nˣ) : N)
              = ((P i : N) * (((P i)⁻¹ : Nˣ) : N)) * y * ((P i : N) * (((P i)⁻¹ : Nˣ) : N)) := by simp only [mul_assoc]
            _ = y := by rw [Units.mul_inv, one_mul, mul_one]
      map_add' := fun x1 x2 => by
        dsimp only [g]
        cases swap i
        · simp only [Bool.false_eq_true, ite_false, mul_add, add_mul]
        · simp only [ite_true]
          rw [Matrix.transpose_add, mul_add, add_mul]
      map_smul' := fun r x => by
        dsimp only [g]
        cases swap i
        · simp only [Bool.false_eq_true, ite_false, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
        · simp only [ite_true, RingHom.id_apply]
          rw [Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc] }
  have hg_tr : ∀ i (x : N), (g i x).trace = x.trace := by
    intro i x
    dsimp only [g]
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    cases swap i
    · rfl
    · exact Matrix.trace_transpose x
  have hg_mul_tr : ∀ i (x y : N), (g i x * g i y).trace = (x * y).trace := by
    intro i x y
    dsimp only [g]
    have h1 : (P i : N) * (if swap i then x.transpose else x) * (((P i)⁻¹ : Nˣ) : N) *
        ((P i : N) * (if swap i then y.transpose else y) * (((P i)⁻¹ : Nˣ) : N)) =
        (P i : N) * ((if swap i then x.transpose else x) * (if swap i then y.transpose else y)) * (((P i)⁻¹ : Nˣ) : N) := by
      calc (P i : N) * (if swap i then x.transpose else x) * (((P i)⁻¹ : Nˣ) : N) *
            ((P i : N) * (if swap i then y.transpose else y) * (((P i)⁻¹ : Nˣ) : N))
          = (P i : N) * (if swap i then x.transpose else x) * ((((P i)⁻¹ : Nˣ) : N) * (P i : N)) *
            (if swap i then y.transpose else y) * (((P i)⁻¹ : Nˣ) : N) := by simp only [mul_assoc]
        _ = (P i : N) * ((if swap i then x.transpose else x) * (if swap i then y.transpose else y)) * (((P i)⁻¹ : Nˣ) : N) := by
            rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    cases swap i
    · simp only [Bool.false_eq_true, ite_false]
    · simp only [ite_true]
      rw [← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm]
  have hDbij : ∀ i : I, Set.BijOn (g i) (D i : Set N) (D (σ i) : Set N) := by
    intro i
    have hle : Submodule.map (gLin i).toLinearMap (D i) ≤ D (σ i) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hDmap i x hx).2
    have heq : Submodule.map (gLin i).toLinearMap (D i) = D (σ i) :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        rw [LinearEquiv.finrank_map_eq, hDdim i, hDdim (σ i)])
    refine ⟨fun x hx => (hDmap i x hx).2, fun x1 _ x2 _ h => (gLin i).injective h, fun y hy => ?_⟩
    rw [← heq] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hx, hxy⟩
  have hLbij : ∀ i : I, Set.BijOn (g i) (L i : Set N) (L (σ i) : Set N) := by
    intro i
    have hmap : ∀ x ∈ L i, g i x ∈ L (σ i) := by
      intro x hx
      obtain ⟨htr, horth⟩ := (hL i x).mp hx
      refine (hL (σ i) (g i x)).mpr ⟨by rw [hg_tr, htr], fun y' hy' => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (hDbij i).2.2 hy'
      rw [hg_mul_tr]
      exact horth y hy
    have hle : Submodule.map (gLin i).toLinearMap (L i) ≤ L (σ i) := by
      rintro _ ⟨x, hx, rfl⟩
      exact hmap x hx
    have heq : Submodule.map (gLin i).toLinearMap (L i) = L (σ i) :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        rw [LinearEquiv.finrank_map_eq, hLdim i, hLdim (σ i)])
    refine ⟨hmap, fun x1 _ x2 _ h => (gLin i).injective h, fun y hy => ?_⟩
    rw [← heq] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hx, hxy⟩
  have hWsupp : ∀ i b, W i b ≤ LinearMap.range (supp i b) := by
    intro i b w hw
    rw [hsr i b, LinearMap.mem_ker]
    have hp := hpl i b ⟨w, hw⟩
    dsimp only at hp
    rw [← hp]
    exact hrp i b (lift i b ⟨w, hw⟩)
  have hWbij : ∀ i b, Set.BijOn (F i) (W i b : Set V) (W (σ i) b : Set V) := by
    intro i b
    let Q1 : S := if b then D i else L i
    let Q2 : S := if b then D (σ i) else L (σ i)
    have hQbij : Set.BijOn (g i) (Q1 : Set N) (Q2 : Set N) := by
      cases b
      · exact hLbij i
      · exact hDbij i
    have himg : (F i) '' {v : V | ∃ (u : T) (x : N), x ∈ Q1 ∧ v = pure u x} =
        {v : V | ∃ (u : T) (x : N), x ∈ Q2 ∧ v = pure u x} := by
      ext w
      constructor
      · rintro ⟨_, ⟨u, x, hx, rfl⟩, rfl⟩
        exact ⟨f i u, g i x, hQbij.1 hx, hF i u x⟩
      · rintro ⟨u', x', hx', rfl⟩
        obtain ⟨x, hx, rfl⟩ := hQbij.2.2 hx'
        refine ⟨pure ((f i).symm u') x, ⟨(f i).symm u', x, hx, rfl⟩, ?_⟩
        rw [hF, LinearEquiv.apply_symm_apply]
    have hmapW : Submodule.map (F i).toLinearMap (W i b) = W (σ i) b := by
      change Submodule.map (F i).toLinearMap (Submodule.span E _) = Submodule.span E _
      rw [LinearMap.map_span]
      congr 1
    refine ⟨fun v hv => ?_, fun v1 _ v2 _ h => (F i).injective h, fun w hw => ?_⟩
    · rw [← hmapW]
      exact ⟨v, hv, rfl⟩
    · rw [← hmapW] at hw
      obtain ⟨v, hv, hvw⟩ := hw
      exact ⟨v, hv, hvw⟩
  exact ⟨hLdim, fun i => ⟨hDbij i, hLbij i⟩, fun i b => ⟨hWsupp i b, hWbij i b⟩⟩
