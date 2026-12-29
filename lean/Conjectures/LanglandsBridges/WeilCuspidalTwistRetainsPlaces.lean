import Mathlib

namespace WeilCuspidalAux

theorem tw_trans {H : Type} [Group H] (φ : MulAut H) {y h k : H}
    (h1 : ∃ c : H, y = c * h * (φ c)⁻¹) (h2 : ∃ c : H, h = c * k * (φ c)⁻¹) :
    ∃ c : H, y = c * k * (φ c)⁻¹ := by
  obtain ⟨c, rfl⟩ := h1
  obtain ⟨c', rfl⟩ := h2
  exact ⟨c * c', by rw [map_mul]; group⟩

theorem tw_symm {H : Type} [Group H] (φ : MulAut H) {y h : H}
    (h1 : ∃ c : H, y = c * h * (φ c)⁻¹) : ∃ c : H, h = c * y * (φ c)⁻¹ := by
  obtain ⟨c, rfl⟩ := h1
  exact ⟨c⁻¹, by rw [map_inv]; group⟩

theorem cycle_twist {H : Type} [Group H] (φ : MulAut H) (ζ α : H) (hrel : ζ * α = α * φ ζ) :
    ∀ n : ℕ, (List.ofFn fun j : Fin n => (φ ^ j.val) (ζ * α)).prod =
        ζ ^ n * (List.ofFn fun j : Fin n => (φ ^ j.val) α).prod ∧
      (List.ofFn fun j : Fin n => (φ ^ j.val) α).prod * (φ ^ n) ζ =
        ζ * (List.ofFn fun j : Fin n => (φ ^ j.val) α).prod := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e1 : (List.ofFn fun j : Fin (n+1) => (φ ^ j.val) (ζ * α)).prod =
        (List.ofFn fun j : Fin n => (φ ^ j.val) (ζ * α)).prod * (φ ^ n) (ζ * α) := by
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.coe_castSucc, Fin.val_last]
    have e2 : (List.ofFn fun j : Fin (n+1) => (φ ^ j.val) α).prod =
        (List.ofFn fun j : Fin n => (φ ^ j.val) α).prod * (φ ^ n) α := by
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.coe_castSucc, Fin.val_last]
    rw [e1, e2, ih1]
    set P := (List.ofFn fun j : Fin n => (φ ^ j.val) α).prod
    have hk : (φ ^ n) α * (φ ^ (n+1)) ζ = (φ ^ n) ζ * (φ ^ n) α := by
      rw [pow_succ, MulAut.mul_apply, ← map_mul, ← hrel, map_mul]
    constructor
    · calc ζ ^ n * P * (φ ^ n) (ζ * α) = ζ ^ n * (P * (φ ^ n) ζ) * (φ ^ n) α := by
            rw [map_mul]
            simp only [mul_assoc]
        _ = ζ ^ (n+1) * (P * (φ ^ n) α) := by
            rw [ih2, pow_succ]
            simp only [mul_assoc]
    · calc P * (φ ^ n) α * (φ ^ (n+1)) ζ = P * ((φ ^ n) α * (φ ^ (n+1)) ζ) := mul_assoc _ _ _
        _ = P * ((φ ^ n) ζ * (φ ^ n) α) := by rw [hk]
        _ = (P * (φ ^ n) ζ) * (φ ^ n) α := (mul_assoc _ _ _).symm
        _ = (ζ * P) * (φ ^ n) α := by rw [ih2]
        _ = ζ * (P * (φ ^ n) α) := mul_assoc _ _ _

theorem isSemisimple_of_semi {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : ∃ (P : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ),
      IsUnit P ∧ X * P = P * Matrix.diagonal b) :
    Module.End.IsSemisimple (Matrix.toLin' X) := by
  classical
  obtain ⟨P, b, hP, hXP⟩ := hX
  set p : Polynomial ℂ := ∏ c ∈ Finset.univ.image b, (Polynomial.X - Polynomial.C c) with hp
  have hsep : p.Separable := by
    rw [hp]
    have hs := (Polynomial.separable_prod_X_sub_C_iff' (f := fun c : ℂ => c)
      (s := Finset.univ.image b)).mpr (fun x _ y _ h => h)
    simpa using hs
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  have hcol : ∀ j, Matrix.toLin' X (P.col j) = b j • P.col j := by
    intro j
    funext i
    rw [Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul]
    have h := congrFun (congrFun hXP i) j
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply]
    rw [h, mul_comm]
  have hli : LinearIndependent ℂ P.col := Matrix.linearIndependent_col_iff_isUnit.mpr hP
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  apply LinearMap.ext_on_range hspan
  intro j
  rw [LinearMap.zero_apply]
  have hev : Module.End.HasEigenvector (Matrix.toLin' X) (b j) (P.col j) :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (hcol j), hli.ne_zero j⟩
  rw [Module.End.aeval_apply_of_hasEigenvector hev]
  have hev0 : p.eval (b j) = 0 := by
    rw [hp, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem b (Finset.mem_univ j))
    simp
  rw [hev0, zero_smul]

theorem semi_of_isSemisimple {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (hX : Module.End.IsSemisimple (Matrix.toLin' X)) :
    ∃ (P : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ),
      IsUnit P ∧ X * P = P * Matrix.diagonal b := by
  classical
  have htop : ⨆ μ : ℂ, Module.End.eigenspace (Matrix.toLin' X) μ = ⊤ := hX.iSup_eigenspace_eq_top
  set s : Set (Fin d → ℂ) := {v | ∃ μ : ℂ, Matrix.toLin' X v = μ • v} with hs
  have hspan : Submodule.span ℂ s = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun μ => ?_
    intro v hv
    exact Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.mp hv⟩
  obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent ℂ s
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range ((↑) : t → (Fin d → ℂ))) := by
    rw [Subtype.range_coe, htspan, hspan]
  let bt : Module.Basis t ℂ (Fin d → ℂ) := Module.Basis.mk hli hsp
  let bb : Module.Basis (Fin d) ℂ (Fin d → ℂ) :=
    bt.reindex (bt.indexEquiv (Pi.basisFun ℂ (Fin d)))
  have hbb : ∀ j, bb j ∈ s := by
    intro j
    simp only [bb, Module.Basis.reindex_apply, bt, Module.Basis.mk_apply]
    exact hts (Subtype.mem _)
  choose μ hμ using hbb
  refine ⟨Matrix.of fun i j => bb j i, μ, ?_, ?_⟩
  · rw [← Matrix.linearIndependent_col_iff_isUnit]
    have hc : (Matrix.of fun i j => bb j i).col = fun j => bb j := by
      funext j i
      rfl
    rw [hc]
    exact bb.linearIndependent
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have h := congrFun (hμ j) i
    rw [Matrix.toLin'_apply] at h
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.of_apply]
    rw [h, mul_comm]

end WeilCuspidalAux

theorem Conjectures.LanglandsBridges.WeilCuspidalTwistRetainsPlaces : (by
  classical
  exact
    ∀ (W G M H V : Type) [Group W] [Group G] [Group M] [Group H]
      [TopologicalSpace W] [TopologicalSpace G] [TopologicalSpace M] [TopologicalSpace H]
      [IsTopologicalGroup H]
      (θ : W →* MulAut G) (μ : W →* MulAut M) (η : W →* MulAut H)
      (i : M →* G) (f : G →* H) (a : W → H)
      (l : W → ℝ) (z : ℝ → M)
      (d : ℕ) (A : H →* Matrix (Fin d) (Fin d) ℂ) (r : ℕ)
      (I : V → Subgroup W) (Φ : V → W) (q : V → ℕ)
      (U S : Set V) (x : V → G) (t : V → M),
      let cycle := fun w y => (List.ofFn fun j : Fin r => (η w ^ j.val) y).prod
      let semi := fun y : H => ∃ (P : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ),
        IsUnit P ∧ A y * P = P * Matrix.diagonal b
      let f₁ := f.comp i
      let b := fun w => f₁ (z (l w)) * a w
      let newPlaces := {v : V | v ∈ S ∧ ∀ w ∈ I v, b w = 1}
      let old := fun v => f (x v) * a (Φ v)
      let fresh := fun v => f₁ (t v) * b (Φ v)
      let same := fun v y h => ∃ c : H, y = c * h * (η (Φ v) c)⁻¹
      (0 < r → (∀ w, η w ^ r = 1) →
      Continuous f → Continuous i → Continuous a → Continuous l → Continuous z →
      (∀ w u, a (w*u) = a w * η w (a u)) →
      (∀ w g, f (θ w g) * a w = a w * η w (f g)) →
      (∀ w m, i (μ w m) = θ w (i m)) →
      (∀ w, semi (cycle w (a w))) →
      (∀ w u, l (w*u) = l w + l u) →
      (∀ u t, z (u+t) = z u * z t) →
      (∀ u, semi (f₁ (z u)) ∧ (∀ w, μ w (z u) = z u) ∧
        ∀ m : M, Commute (z u) m) →
      (Uᶜ).Finite → U ⊆ S →
      (∀ v ∈ U, 1 < q v ∧ l (Φ v) = -Real.log (q v) ∧
        (∀ w ∈ I v, a w = 1 ∧ l w = 0) ∧
        ∃ g : G, x v = g * i (z (-Real.log (q v)) * t v) * (θ (Φ v) g)⁻¹) →
      Continuous f₁ ∧ Continuous b ∧
      (∀ w u, b (w*u) = b w * η w (b u)) ∧
      (∀ w m, f₁ (μ w m) * b w = b w * η w (f₁ m)) ∧
      (∀ w m, f₁ m * b w = f (i (z (l w) * m)) * a w) ∧
      (∀ w, semi (cycle w (b w))) ∧
      U ⊆ newPlaces ∧ (newPlacesᶜ).Finite ∧
      (∀ v ∈ U, same v (old v) (fresh v)) ∧
      (∀ (y : V → H) (P : Set V), (∀ v ∈ U, (same v (y v) (fresh v) ↔
        same v (y v) (old v))) ∧
        (∀ T : Set V, (T ⊆ U → T ⊆ P → (∀ v ∈ T, same v (y v) (fresh v)) →
          T ⊆ P ∧ ∀ v ∈ T, same v (y v) (old v))) ∧
        ((∀ v ∈ newPlaces ∩ P, same v (y v) (fresh v)) →
          ∀ v ∈ U ∩ P, same v (y v) (old v)) ∧
        (newPlaces ⊆ P → (∀ v ∈ newPlaces, same v (y v) (fresh v)) →
          U ⊆ P ∧ ∀ v ∈ U, same v (y v) (old v))))) := by
  intro W G M H V iW iG iM iH tW tG tM tH tgH θ μ η i f a l z d A r I Φ q U S x t
  dsimp only
  intro hr hηr hf hi ha hl hz h8 h9 h10 h11 h12 h13 h14 hUc hUS h17
  have hz0 : z 0 = 1 := by
    have h := h13 0 0
    rw [add_zero] at h
    exact mul_left_cancel (a := z 0) (by rw [mul_one]; exact h.symm)
  have hrel : ∀ w u', f (i (z u')) * a w = a w * η w (f (i (z u'))) := by
    intro w u'
    have h := h9 w (i (z u'))
    rwa [← h10, (h14 u').2.1 w] at h
  have hcomm : ∀ u' m, f (i (z u')) * f (i m) = f (i m) * f (i (z u')) := by
    intro u' m
    exact ((((h14 u').2.2 m).map i).map f).eq
  have hzpow : ∀ n : ℕ, ∀ u : ℝ, z ((n : ℝ) * u) = z u ^ n := by
    intro n u
    induction n with
    | zero => simp [hz0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h13, ih, pow_succ]
  have hc7 : U ⊆ {v | v ∈ S ∧ ∀ w ∈ I v, (f.comp i) (z (l w)) * a w = 1} := by
    intro v hv
    refine ⟨hUS hv, fun w hw => ?_⟩
    obtain ⟨ha1, hl0⟩ := (h17 v hv).2.2.1 w hw
    show f (i (z (l w))) * a w = 1
    rw [ha1, hl0, hz0, map_one, map_one, mul_one]
  have hc9 : ∀ v ∈ U, ∃ c : H, f (x v) * a (Φ v) =
      c * ((f.comp i) (t v) * ((f.comp i) (z (l (Φ v))) * a (Φ v))) * (η (Φ v) c)⁻¹ := by
    intro v hv
    obtain ⟨_, hlq, _, g, hxg⟩ := h17 v hv
    refine ⟨f g, ?_⟩
    show f (x v) * a (Φ v) =
      f g * (f (i (t v)) * (f (i (z (l (Φ v)))) * a (Φ v))) * (η (Φ v) (f g))⁻¹
    have hθ : (f (θ (Φ v) g))⁻¹ * a (Φ v) = a (Φ v) * (η (Φ v) (f g))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h9, mul_inv_cancel_right]
    rw [hxg, hlq]
    simp only [map_mul, map_inv, mul_assoc]
    rw [hθ, ← mul_assoc (f (i (z (-Real.log (q v))))) (f (i (t v))),
      hcomm (-Real.log (q v)) (t v), mul_assoc]
  have hiff : ∀ v ∈ U, ∀ y : H,
      ((∃ c : H, y = c * ((f.comp i) (t v) * ((f.comp i) (z (l (Φ v))) * a (Φ v))) *
        (η (Φ v) c)⁻¹) ↔ (∃ c : H, y = c * (f (x v) * a (Φ v)) * (η (Φ v) c)⁻¹)) := by
    intro v hv y
    constructor
    · intro hy
      exact WeilCuspidalAux.tw_trans (η (Φ v)) hy (WeilCuspidalAux.tw_symm (η (Φ v)) (hc9 v hv))
    · intro hy
      exact WeilCuspidalAux.tw_trans (η (Φ v)) hy (hc9 v hv)
  refine ⟨hf.comp hi, (((hf.comp hi).comp hz).comp hl).mul ha, ?_, ?_, ?_, ?_, hc7,
    hUc.subset (Set.compl_subset_compl.mpr hc7), hc9, ?_⟩
  · intro w u
    show f (i (z (l (w * u)))) * a (w * u) = f (i (z (l w))) * a w * η w (f (i (z (l u))) * a u)
    rw [h12, h13, h8, map_mul, map_mul, map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (f (i (z (l u)))) (a w), hrel w (l u)]
    simp only [mul_assoc]
  · intro w m
    show f (i (μ w m)) * (f (i (z (l w))) * a w) = f (i (z (l w))) * a w * η w (f (i m))
    have hfm : f (i (μ w m)) * a w = a w * η w (f (i m)) := by
      rw [h10]
      exact h9 w (i m)
    calc f (i (μ w m)) * (f (i (z (l w))) * a w)
        = f (i (z (l w))) * (f (i (μ w m)) * a w) := by
          rw [← mul_assoc, ← hcomm (l w) (μ w m), mul_assoc]
      _ = f (i (z (l w))) * a w * η w (f (i m)) := by rw [hfm, mul_assoc]
  · intro w m
    show f (i m) * (f (i (z (l w))) * a w) = f (i (z (l w) * m)) * a w
    rw [map_mul, map_mul, ← mul_assoc, ← hcomm (l w) m]
  · intro w
    show ∃ (P : Matrix (Fin d) (Fin d) ℂ) (b : Fin d → ℂ), IsUnit P ∧
      A ((List.ofFn fun j : Fin r => (η w ^ j.val) (f (i (z (l w))) * a w)).prod) * P =
        P * Matrix.diagonal b
    obtain ⟨hc1, hc2⟩ := WeilCuspidalAux.cycle_twist (η w) (f (i (z (l w)))) (a w) (hrel w (l w)) r
    rw [hηr w, MulAut.one_apply] at hc2
    rw [hc1, map_mul]
    have hpow : f (i (z (l w))) ^ r = (f.comp i) (z ((r : ℝ) * l w)) := by
      rw [hzpow, MonoidHom.comp_apply, map_pow, map_pow]
    have hs1 := WeilCuspidalAux.isSemisimple_of_semi _ ((h14 ((r : ℝ) * l w)).1)
    rw [← hpow] at hs1
    have hs2 := WeilCuspidalAux.isSemisimple_of_semi _ (h11 w)
    have hPa : Commute (f (i (z (l w)))) (List.ofFn fun j : Fin r => (η w ^ j.val) (a w)).prod :=
      hc2.symm
    have hcommA : Commute (A (f (i (z (l w))) ^ r))
        (A (List.ofFn fun j : Fin r => (η w ^ j.val) (a w)).prod) := (hPa.pow_left r).map A
    have hmulL : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
        Matrix.toLin' X * Matrix.toLin' Y = Matrix.toLin' (X * Y) := by
      intro X Y
      rw [Matrix.toLin'_mul]
      rfl
    have hcommL : Commute (Matrix.toLin' (A (f (i (z (l w))) ^ r)))
        (Matrix.toLin' (A (List.ofFn fun j : Fin r => (η w ^ j.val) (a w)).prod)) := by
      show _ * _ = _ * _
      rw [hmulL, hmulL, hcommA.eq]
    have hs := Module.End.IsSemisimple.mul_of_commute hcommL hs1 hs2
    rw [hmulL] at hs
    exact WeilCuspidalAux.semi_of_isSemisimple _ hs
  · intro y P
    refine ⟨fun v hv => hiff v hv (y v), ?_, ?_, ?_⟩
    · intro T hTU hTP hT
      exact ⟨hTP, fun v hv => (hiff v (hTU hv) (y v)).mp (hT v hv)⟩
    · intro hNP v hv
      exact (hiff v hv.1 (y v)).mp (hNP v ⟨hc7 hv.1, hv.2⟩)
    · intro hNP hN
      exact ⟨hc7.trans hNP, fun v hv => (hiff v hv (y v)).mp (hN v (hc7 hv))⟩
