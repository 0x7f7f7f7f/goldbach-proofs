import Mathlib

private theorem awayUnit {B : Type} [AddCommGroup B] [Module ℂ B]
    (A : Subalgebra ℂ (Module.End ℂ B)) (e : Module.End ℂ B)
    (hr : ∀ D : Submodule ℂ B, (∀ a ∈ A, ∀ x ∈ D, a x ∈ D) → D = ⊥ ∨ D = ⊤)
    (he : e ∈ A) (hee : e * e = e) :
    let W := LinearMap.range e
    ∀ [FiniteDimensional ℂ W] (I : Type) [Fintype I] [DecidableEq I]
      (b : Module.Basis I ℂ W),
    ∃ E : I → I → Module.End ℂ B, ∀ i j, E i j ∈ A ∧ e * E i j * e = E i j ∧
      ∀ k, E i j (b k).val = if j = k then (b i).val else 0 := by
  classical
  intro W _ I _ _ b
  have fixed (x : W) : e x.val = x.val := by
    obtain ⟨x, y, rfl⟩ := x
    exact DFunLike.congr_fun hee y
  have orbit (x : B) (hx : x ≠ 0) (y : B) : ∃ a : A, a • x = y := by
    let D := LinearMap.range (LinearMap.toSpanSingleton A B x)
    have inv : ∀ a ∈ A, ∀ z ∈ D.restrictScalars ℂ, a z ∈ D.restrictScalars ℂ :=
      fun a ha _ hz => D.smul_mem (⟨a,ha⟩ : A) hz
    rcases hr _ inv with h | h
    · have hm : x ∈ D.restrictScalars ℂ := ⟨1, one_smul A x⟩
      rw [h, Submodule.mem_bot] at hm
      contradiction
    · have hy : y ∈ D.restrictScalars ℂ := by rw [h]; exact Submodule.mem_top
      exact hy
  have unit (i j : I) : ∃ T ∈ A, e * T * e = T ∧
      ∀ k, T (b k).val = if j = k then (b i).val else 0 := by
    have hW : Nontrivial W := ⟨b i, 0, b.ne_zero i⟩
    have hB : Nontrivial B := ⟨(b i).val, 0, fun h => b.ne_zero i (Subtype.ext h)⟩
    have hs : IsSimpleModule A B := isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨hB, orbit⟩
    have scalar (f : Module.End A B) : ∃ c : ℂ, ∀ x : B, f x = c • x := by
      have hfe (x : B) : f (e x) = e (f x) := f.map_smul (⟨e, he⟩ : A) x
      let g : Module.End ℂ W := (f.restrictScalars ℂ).restrict (by
        rintro x ⟨y, rfl⟩
        exact ⟨f y, (hfe y).symm⟩)
      obtain ⟨c, hc⟩ := g.exists_eigenvalue
      obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
      have fx : f x.val = c • x.val := congrArg Subtype.val hx.apply_eq_smul
      refine ⟨c, fun y => ?_⟩
      obtain ⟨a, rfl⟩ := orbit x.val (fun h => hx.2 (Subtype.ext h)) y
      rw [map_smul, fx, smul_comm]
    let L : Module.End ℂ B := ((b.coord j).comp e.rangeRestrict).smulRight (b i).val
    let T : Module.End (Module.End A B) B :=
      { toFun := L
        map_add' := L.map_add
        map_smul' := by
          intro f x
          change L (f x) = f (L x)
          obtain ⟨c, hc⟩ := scalar f
          rw [hc, hc, map_smul] }
    obtain ⟨a, ha⟩ := jacobson_density T (Finset.univ.image fun k => (b k).val)
    refine ⟨e * a.val * e, A.mul_mem (A.mul_mem he a.property) he, ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, hee, mul_assoc, hee]
    intro k
    have hka : a.val (b k).val = L (b k).val :=
      (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).symm
    have eq : e.rangeRestrict (b k).val = b k := Subtype.ext (fixed (b k))
    rw [mul_apply_eq_comp, mul_apply_eq_comp, fixed, hka]
    simp [L, eq, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
    split <;> simp [fixed]
  choose E hE using unit
  exact ⟨E, hE⟩

private theorem awayExpansion : ∀ (V B S T : Type)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
    (e : Module.End ℂ B) (u : S → Module.End ℂ V) (v : T → Module.End ℂ B),
    (∀ y, e y = y ↔ ∀ t, v t y = y) →
    let W := LinearMap.range e
    ∀ [FiniteDimensional ℂ W] (I : Type) [Fintype I] [DecidableEq I]
      (b : Module.Basis I ℂ W),
      let M := TensorProduct ℂ V B
      let away := fun a : Module.End ℂ B =>
        TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) a
      let loc := fun s => TensorProduct.map (u s) (LinearMap.id : B →ₗ[ℂ] B)
      let pure := fun (x : V) (y : B) => TensorProduct.tmul ℂ x y
      ∀ g : M, (∀ s, loc s g = g) → (∀ t, away (v t) g = g) →
        ∃ x : I → V, (∀ i s, u s (x i) = x i) ∧ g = ∑ i, pure (x i) (b i).val := by
  classical
  intro V B S T _ _ _ _ e u v hfix W _ I _ _ b M away loc pure g hloc haway
  let L := TensorProduct.equivFinsuppOfBasisLeft (N := B) (Module.Free.chooseBasis ℂ V)
  have left (a : Module.End ℂ B) (y : TensorProduct ℂ V B) (j : Module.Free.ChooseBasisIndex ℂ V) :
      L (away a y) j = a (L y j) := by
    induction y using TensorProduct.inductionOn with
    | tmul x z => simp [L, away]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have he : away e g = g := by
    apply L.injective
    ext j
    rw [left, hfix]
    intro t
    rw [← left, haway]
  let π := TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) e.rangeRestrict
  let ι := TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) W.subtype
  have lift (y : TensorProduct ℂ V B) : ι (π y) = away e y := by
    induction y using TensorProduct.inductionOn with
    | tmul x z => simp [ι, π, away, LinearMap.rangeRestrict]
    | add x y hx hy => simp only [map_add, hx, hy]
  let R := TensorProduct.equivFinsuppOfBasisRight (M := V) b
  have right (s : S) (y : TensorProduct ℂ V B) (i : I) :
      R (π (loc s y)) i = u s (R (π y) i) := by
    induction y using TensorProduct.inductionOn with
    | tmul x z => simp [R, π, loc]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  refine ⟨fun i => R (π g) i, fun i s => ?_, ?_⟩
  · rw [← right, hloc]
  · have hr : π g = ∑ i, TensorProduct.tmul ℂ (R (π g) i) (b i) := by
      have h := R.symm_apply_apply (π g)
      unfold R at h
      rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      exact h.symm
    calc
      g = ι (π g) := (lift g |>.trans he).symm
      _ = _ := by
        conv_lhs => rw [hr, map_sum]
        simp [ι, pure]

private theorem awayLaws {B : Type} [AddCommGroup B] [Module ℂ B]
    (A : Subalgebra ℂ (Module.End ℂ B)) (e : Module.End ℂ B) (hee : e * e = e)
    {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I ℂ (LinearMap.range e))
    (E : I → I → Module.End ℂ B)
    (hE : ∀ i j, E i j ∈ A ∧ e * E i j * e = E i j ∧
      ∀ k, E i j (b k).val = if j = k then (b i).val else 0) :
    (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧
    (∑ i, E i i) = e := by
  have right (i j : I) : E i j * e = E i j := by
    calc
      _ = e * E i j * e * e := by rw [(hE i j).2.1]
      _ = _ := by rw [mul_assoc (e * E i j), hee, (hE i j).2.1]
  have agree {L R : Module.End ℂ B} (hl : L*e = L) (hr : R*e = R)
      (hb : ∀ k, L (b k).val = R (b k).val) : L = R := by
    have hk : L.comp (LinearMap.range e).subtype = R.comp (LinearMap.range e).subtype :=
      b.ext hb
    apply LinearMap.ext
    intro x
    exact (DFunLike.congr_fun hl.symm x).trans
      ((DFunLike.congr_fun hk (e.rangeRestrict x)).trans (DFunLike.congr_fun hr x))
  have fixed (k : I) : e (b k).val = (b k).val := by
    obtain ⟨x, hx⟩ := (b k).property
    rw [← hx]
    exact DFunLike.congr_fun hee x
  constructor
  · intro i j k l
    apply agree
    · rw [mul_assoc, right]
    · split
      · exact right i l
      · exact zero_mul _
    · intro m
      change E i j (E k l (b m).val) = _
      rw [(hE k l).2.2 m]
      by_cases he : l = m
      · rw [ite_eq_left he, (hE i j).2.2 k]
        split
        · rw [(hE i l).2.2 m, ite_eq_left he]
        · rfl
      · rw [ite_eq_right he, map_zero]
        split
        · rw [(hE i l).2.2 m, ite_eq_right he]
        · rfl
  · refine agree ?_ hee ?_
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => right i i)
    · intro k
      rw [LinearMap.sum_apply, fixed]
      simp only [fun i => (hE i i).2.2 k, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem awayTwo (V B : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup B] [Module ℂ B] :
    let pure := fun (x : V) (y : B) => TensorProduct.tmul ℂ x y
    ∀ (x : Fin 2 → V) (y : Fin 2 → B), LinearIndependent ℂ x →
      LinearIndependent ℂ y → ∀ a d, pure (x 0) (y 0) + pure (x 1) (y 1) ≠ pure a d := by
  intro pure x y hx hy a d he
  obtain ⟨f, hf⟩ := hx.repr.exists_extend
  have hf' (i : Fin 2) : f (x i) = Finsupp.single i 1 := by
    let v : Submodule.span ℂ (Set.range x) := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
    exact (DFunLike.congr_fun hf v).trans (hx.repr_eq_single i v rfl)
  let c (i : Fin 2) : V →ₗ[ℂ] ℂ := (Finsupp.lapply i).comp f
  have hc (i j : Fin 2) : c i (x j) = if j = i then 1 else 0 := by
    change f (x j) i = _
    rw [hf', Finsupp.single_apply]
  have h (i : Fin 2) : y i = c i a • d := by
    have eq := congrArg (fun t => TensorProduct.lid ℂ B
      (TensorProduct.map (c i) (LinearMap.id : B →ₗ[ℂ] B) t)) he
    fin_cases i <;> simpa [pure, hc] using eq
  obtain ⟨h1, hne⟩ := linearIndependent_fin2.mp hy
  have hca : c 1 a ≠ 0 := by
    intro hn
    exact h1 (by rw [h, hn, zero_smul])
  apply hne (c 0 a / c 1 a)
  rw [h 0, h 1, smul_smul, div_mul_cancel₀ _ hca]

set_option maxHeartbeats 1000000 in

theorem Conjectures.Liuxiv.AwayCornerProjection : (∀ (V B J S T : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
    (A : Subalgebra ℂ (Module.End ℂ B)) (e : Module.End ℂ B)
    (u : S → Module.End ℂ V) (v : T → Module.End ℂ B),
    (∀ D : Submodule ℂ B, (∀ a ∈ A, ∀ x ∈ D, a x ∈ D) → D = ⊥ ∨ D = ⊤) →
    e ∈ A → e * e = e → (∀ b, e b = b ↔ ∀ t, v t b = b) →
    let W := LinearMap.range e
    ∀ [FiniteDimensional ℂ W] (I : Type) [Fintype I] [DecidableEq I]
      (b : Module.Basis I ℂ W),
      let M := TensorProduct ℂ V B
      let away := fun a : Module.End ℂ B =>
        TensorProduct.map (LinearMap.id : V →ₗ[ℂ] V) a
      let loc := fun s => TensorProduct.map (u s) (LinearMap.id : B →ₗ[ℂ] B)
      let pure := fun (x : V) (y : B) => TensorProduct.tmul ℂ x y
      ∃ E : I → I → Module.End ℂ B,
        (∀ i j, E i j ∈ A ∧ e * E i j * e = E i j ∧
          ∀ k, E i j (b k).val = if j = k then (b i).val else 0) ∧
        (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧
        (∑ i, E i i) = e ∧
        (∀ (H : J → Module.End ℂ M) (c : J → ℂ) (g : M),
          (∀ j, ∀ a ∈ A, Commute (H j) (away (e * a * e))) →
          g ≠ 0 → (∀ s, loc s g = g) → (∀ t, away (v t) g = g) →
          (∀ j, H j g = c j • g) →
          ∃ x : I → V, (∀ i s, u s (x i) = x i) ∧
            g = ∑ i, pure (x i) (b i).val ∧
            (∀ i l, away (E i l) g = pure (x l) (b i).val) ∧
            ∃ i, pure (x i) (b i).val ≠ 0 ∧
              ∀ j, H j (pure (x i) (b i).val) = c j • pure (x i) (b i).val) ∧
        ∀ (x : Fin 2 → V) (y : Fin 2 → B), LinearIndependent ℂ x →
          LinearIndependent ℂ y → ∀ a d, pure (x 0) (y 0) + pure (x 1) (y 1) ≠ pure a d) := by
  intro V B J S T _ _ _ _ A e u v hr he hee hf W _ I _ _ b M away loc pure
  classical
  obtain ⟨E,hE⟩ := awayUnit A e hr he hee I b
  obtain ⟨hm,hs⟩ := awayLaws A e hee b E hE
  refine ⟨E,hE,hm,hs,?_,awayTwo V B⟩
  intro H c g commute nz fixed localFix scalar
  obtain ⟨x,hx,hg⟩ := awayExpansion V B S T e u v hf I b g fixed localFix
  have project (i l : I) : away (E i l) g = pure (x l) (b i).val := by
    rw [hg,map_sum]
    rw [Fintype.sum_eq_single l]
    · simp [away,pure,TensorProduct.map_tmul,(hE i l).2.2]
    · intro k hk
      simp [away,pure,TensorProduct.map_tmul,(hE i l).2.2,Ne.symm hk]
  refine ⟨x,hx,hg,project,?_⟩
  obtain ⟨i,hi⟩ : ∃ i, pure (x i) (b i).val ≠ 0 := by
    by_contra! h
    apply nz
    exact hg.trans (Finset.sum_eq_zero fun i _ => h i)
  refine ⟨i,hi,?_⟩
  intro j
  have hj := commute j _ (hE i i).1
  rw [(hE i i).2.1] at hj
  have eq : H j (away (E i i) g) = away (E i i) (H j g) := DFunLike.congr_fun hj.eq g
  rwa [project,scalar,map_smul,project] at eq
