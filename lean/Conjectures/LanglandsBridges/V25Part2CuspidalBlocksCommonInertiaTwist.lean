import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

private def tw_eq {Γ k : Type} [Field k] {n : ℕ}
    (r t : Γ → Matrix (Fin n) (Fin n) k) :=
  ∃ B : Matrix (Fin n) (Fin n) k, IsUnit B ∧ ∀ g, B * r g = t g * B

section
variable {Γ k : Type} [Field k] {n : ℕ}
  {r t u : Γ → Matrix (Fin n) (Fin n) k}

private theorem tw_symm (h : tw_eq r t) : tw_eq t r := by
  obtain ⟨B, hB, he⟩ := h
  refine ⟨↑(hB.unit⁻¹), ⟨hB.unit⁻¹, rfl⟩, ?_⟩
  intro g
  apply hB.mul_left_cancel
  rw [← mul_assoc, hB.mul_val_inv, one_mul, ← mul_assoc, he g,
    mul_assoc, hB.mul_val_inv, mul_one]

private theorem tw_trans (h : tw_eq r t) (h' : tw_eq t u) : tw_eq r u := by
  obtain ⟨B, hB, he⟩ := h
  obtain ⟨C, hC, hf⟩ := h'
  refine ⟨C * B, hC.mul hB, ?_⟩
  intro g
  rw [mul_assoc, he g, ← mul_assoc, hf g, mul_assoc]

private theorem tw_scale [Group Γ] (h : tw_eq r t) (χ : Γ →* kˣ) :
    tw_eq (fun g => (χ g : k) • r g) (fun g => (χ g : k) • t g) := by
  obtain ⟨B, hB, he⟩ := h
  refine ⟨B, hB, ?_⟩
  intro g
  rw [Matrix.mul_smul, Matrix.smul_mul, he g]

private theorem tw_char (h : tw_eq r t) (g : Γ) : (r g).charpoly = (t g).charpoly := by
  obtain ⟨B, hB, he⟩ := h
  have hc := Matrix.charpoly_mul_comm (↑(hB.unit⁻¹)) (B * r g)
  rw [← mul_assoc, hB.val_inv_mul, one_mul, he g, mul_assoc, hB.mul_val_inv, mul_one] at hc
  exact hc

private theorem tw_one (h : tw_eq r t) (g : Γ) (ht : t g = 1) : r g = 1 := by
  obtain ⟨B, hB, he⟩ := h
  apply hB.mul_left_cancel
  rw [he g, ht, one_mul, mul_one]

end

private theorem tw_sign {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
    {r t : Γ →* Matrix (Fin n) (Fin n) k} (h : tw_eq r t) (χ : Γ →* kˣ)
    (hs : ∃ B : Matrix (Fin n) (Fin n) k, IsUnit B ∧ ∀ g,
      (t g).transpose * B * t g = (χ g : k) • B) :
    tw_eq r (fun g => (χ g : k) • (r g⁻¹).transpose) := by
  obtain ⟨A, hAu, hA⟩ := h
  obtain ⟨B, hBu, hB⟩ := hs
  have hAt : IsUnit A.transpose := (Matrix.isUnit_transpose A).mpr hAu
  refine ⟨A.transpose * B * A, (hAt.mul hBu).mul hAu, ?_⟩
  intro g
  have ht : B * t g = (χ g : k) • ((t g⁻¹).transpose * B) := by
    have he := congrArg (fun M => (t g⁻¹).transpose * M) (hB g)
    change (t g⁻¹).transpose * ((t g).transpose * B * t g) =
      (t g⁻¹).transpose * ((χ g : k) • B) at he
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel,
      map_one, Matrix.transpose_one, one_mul, Matrix.mul_smul] at he
    exact he
  have htr : A.transpose * (t g⁻¹).transpose = (r g⁻¹).transpose * A.transpose := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hA g⁻¹]
  calc
    A.transpose * B * A * r g = A.transpose * (B * (A * r g)) := by
      simp only [mul_assoc]
    _ = A.transpose * ((B * t g) * A) := by rw [hA g, mul_assoc B (t g) A]
    _ = (χ g : k) • ((A.transpose * (t g⁻¹).transpose) * B * A) := by
      rw [ht, Matrix.smul_mul, Matrix.mul_smul]
      simp only [mul_assoc]
    _ = ((χ g : k) • (r g⁻¹).transpose) * (A.transpose * B * A) := by
      rw [htr, Matrix.smul_mul]
      simp only [mul_assoc]

private theorem tw_scalar {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
    {t : Γ →* Matrix (Fin n) (Fin n) k} (hn : 0 < n) (χ : Γ →* kˣ)
    (hs : ∃ B : Matrix (Fin n) (Fin n) k, IsUnit B ∧ ∀ g,
      (t g).transpose * B * t g = (χ g : k) • B)
    (g : Γ) (a : kˣ) (hg : t g = (a : k) • 1) : χ g = a^2 := by
  obtain ⟨B, hBu, hB⟩ := hs
  have he := hB g
  rw [hg, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, one_mul,
    Matrix.mul_smul, mul_one, smul_smul] at he
  have hu : (χ g : k) • (1 : Matrix (Fin n) (Fin n) k) =
      ((a : k) * (a : k)) • (1 : Matrix (Fin n) (Fin n) k) := by
    apply hBu.mul_right_cancel
    rw [Matrix.smul_mul, Matrix.smul_mul, one_mul]
    exact he.symm
  let i : Fin n := ⟨0, hn⟩
  apply Units.ext
  have hi := congrArg (fun M : Matrix (Fin n) (Fin n) k => M i i) hu
  simpa [Matrix.smul_apply, pow_two] using hi

private theorem tw_extend {G B k : Type} [Group G] [CommGroup B] [Finite B]
    [Field k] [IsAlgClosed k] (j : G →* B) (a : G →* kˣ) (h : j.ker ≤ a.ker) :
    ∃ θ : B →* kˣ, ∀ g, θ (j g) = (a g)⁻¹ := by
  letI : DivisibleBy (Additive kˣ) ℕ := by
    apply divisibleByOfSMulRightSurj
    intro n hn y
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (y.toMul : k) (Nat.pos_of_ne_zero hn)
    have hne : x ≠ 0 := by
      intro he
      rw [he, zero_pow hn] at hx
      exact y.toMul.ne_zero hx.symm
    refine ⟨Additive.ofMul (Units.mk0 x hne), ?_⟩
    apply Additive.toMul.injective
    change (Units.mk0 x hne : kˣ) ^ n = y.toMul
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hx
  letI : DivisibleBy (Additive kˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have hker : j.rangeRestrict.ker ≤ a.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact h
  let φ : ↥j.range →* kˣ :=
    j.rangeRestrict.liftOfSurjective j.rangeRestrict_surjective ⟨a, hker⟩
  have hφ (g : G) : φ (j.rangeRestrict g) = a g :=
    j.rangeRestrict.liftOfRightInverse_comp_apply (Function.surjInv j.rangeRestrict_surjective)
      (Function.rightInverse_surjInv j.rangeRestrict_surjective) ⟨a, hker⟩ g
  have hi : Function.Injective (MonoidHom.toAdditive j.range.subtype) := by
    intro x y he
    apply Additive.toMul.injective
    apply Subtype.ext
    exact congrArg (fun t : Additive B => t.toMul) he
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive j.range.subtype) hi (MonoidHom.toAdditive φ)
  let χ : B →* kˣ := MonoidHom.toAdditive.symm ψ
  refine ⟨χ⁻¹, ?_⟩
  intro g
  have he : χ (j g) = φ (j.rangeRestrict g) :=
    congrArg (fun t : Additive kˣ => t.toMul)
      (DFunLike.congr_fun hψ (Additive.ofMul (j.rangeRestrict g)))
  change (χ (j g))⁻¹ = (a g)⁻¹
  rw [he, hφ]
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V25Part2CuspidalBlocksCommonInertiaTwist : (by
  classical
  exact
    ∀ (Γ L k X I : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [Field L] [Field k] [Algebra L k] [IsAlgClosed k] [TopologicalSpace k]
      (ι : k ≃+* ℂ) (Iner : X → Subgroup Γ) (φ : X → Γ)
      (d : I → ℕ) (C : ℕ → Type),
      let M := fun n => Matrix (Fin n) (Fin n) k
      let twin := fun {n : ℕ} (r t : Γ → M n) =>
        ∃ B : M n, IsUnit B ∧ ∀ g, B * r g = t g * B
      let fin := fun χ : Γ →* kˣ =>
        Continuous χ ∧ ∃ n : ℕ, 0 < n ∧ ∀ g, χ g ^ n = 1
      let ur := fun {n : ℕ} (r : Γ → M n) v =>
        ∀ h ∈ Iner v, r h = 1
      let stable := fun {n : ℕ} (r : Γ →* M n) (U : Submodule k (Fin n → k)) =>
        ∀ g x, x ∈ U → (r g).mulVec x ∈ U
      let good := fun {n : ℕ} (r : Γ →* M n) =>
        0 < n ∧ Continuous r ∧
        (∃ E : Subalgebra L k, FiniteDimensional L ↥E ∧ ∀ g i j, r g i j ∈ E) ∧ (∀ U, stable r U → U = ⊥ ∨ U = ⊤) ∧
          (∃ a : ℕ, 0 < a ∧ ∀ g, (r g).det ^ a = 1) ∧
          Set.Finite {v | ¬ ur r v}
      ∀ (V : ∀ i, Γ →* M (d i))
        (lab : ∀ n, C n → Γ →* M n)
        (dual : ∀ n, C n → C n)
        (tw : ∀ n, C n → (Γ →* kˣ) → C n)
        (sat : ∀ n, C n → X → Option (Polynomial k)),
        let sign := fun {n : ℕ} (r : Γ →* M n) (χ : Γ →* kˣ) =>
          ∃ B : M n, IsUnit B ∧ ∀ g, (r g).transpose * B * r g = (χ g : k) • B
        let twist := fun {n : ℕ} (r : Γ → M n) (χ : Γ →* kˣ) =>
          fun g => (χ g : k) • r g
        let spectrum := fun {n : ℕ} (A : M n) =>
          ∀ z, A.charpoly.eval z = 0 → ‖ι z‖ = 1
        (∀ i, good (V i)) →
        (∀ i j (h : d i = d j), twin (n := d j) (h ▸ V i : Γ →* M (d j)) (V j) → i = j) →
        (∀ n (r : Γ →* M n), good r → ∃ x, twin (lab n x) r) →
        (∀ n x y, twin (lab n x) (lab n y) → x = y) →
        (∀ n x, twin (lab n (dual n x)) (fun g => (lab n x g⁻¹).transpose)) →
        (∀ n x χ, fin χ → twin (lab n (tw n x χ)) (twist (lab n x) χ)) →
        (∀ n x v, ur (lab n x) v →
          sat n x v = some (lab n x (φ v)).charpoly ∧ spectrum (lab n x (φ v))) →
        ∃ τ : ∀ i, C (d i),
          (∀ i j (h : d i = d j), (h ▸ τ i : C (d j)) = τ j → i = j) ∧
          (∀ i, twin (lab (d i) (τ i)) (V i) ∧
            (∀ v, ur (V i) v → sat (d i) (τ i) v = some (V i (φ v)).charpoly) ∧
            ∀ χ, fin χ → sign (V i) χ → tw (d i) (dual (d i) (τ i)) χ = τ i) ∧
          ∀ (v : X) (a : ↥(Iner v) →* kˣ),
            (∃ n : ℕ, 0 < n ∧ ∀ g, a g ^ n = 1) →
            (∀ i (g : Iner v), V i g.val = (a g : k) • (1 : M (d i))) →
            ∀ (B U D W : Type) [CommGroup B] [Finite B] [CommGroup U] [CommGroup D]
              [CommGroup W] (r : ↥(Iner v) →* U)
              (j : U →* B) (c : D →* U) (f : D →* W),
              Function.Injective f →
              (∀ u, j u = 1 → ∃ z, u = c z ∧ f z = 1) →
              (∀ g, r g = 1 → a g = 1) →
              (∀ θ : B →* kˣ, ∃ ζ : Γ →* kˣ,
                fin ζ ∧ ∀ g : Iner v, ζ g.val = θ (j (r g))) →
              ∃ ζ : Γ →* kˣ, fin ζ ∧
                ((∀ i, ur (V i) v) → ζ = 1) ∧
                (∀ i,
                  let R := twist (V i) ζ
                  ur R v ∧
                  sat (d i) (tw (d i) (τ i) ζ) v = some (R (φ v)).charpoly ∧
                  spectrum (R (φ v))) ∧
                ∀ χ, fin χ → (∃ i, sign (V i) χ) →
                  ∀ g ∈ Iner v, χ g * ζ g ^ 2 = 1) := by
  classical
  intro Γ L k X I _ _ _ _ _ _ _ _ ι Iner φ d C M twin fin ur stable good
  intro V lab dual tw sat sign twist spectrum hg hinj hex heq hd ht hs
  choose τ hτ using fun i => hex _ (V i) (hg i)
  have htau (i : I) : tw_eq (lab (d i) (τ i)) (V i) := hτ i
  have match_sat (n : ℕ) (x : C n) (w : Γ → M n) (v : X)
      (he : tw_eq (lab n x) w) (hw : ur w v) :
      sat n x v = some (w (φ v)).charpoly ∧ spectrum (w (φ v)) := by
    have hl : ur (lab n x) v := fun g hg => tw_one he g (hw g hg)
    obtain ⟨h1,h2⟩ := hs n x v hl
    rw [tw_char he] at h1
    unfold spectrum at h2
    rw [tw_char he] at h2
    exact ⟨h1,h2⟩
  refine ⟨τ,?_,?_,?_⟩
  · intro i j h ht'
    have tr (n m : ℕ) (e : n = m) (x : C n) (w : Γ →* M n)
        (h : tw_eq (lab n x) w) :
        tw_eq (lab m (e ▸ x)) (e ▸ w : Γ →* M m) := by
      subst m
      exact h
    have hi := tr _ _ h (τ i) (V i) (htau i)
    rw [ht'] at hi
    exact hinj i j h (tw_trans (tw_symm hi) (htau j))
  · intro i
    refine ⟨hτ i,fun v hv => (match_sat _ _ _ v (htau i) hv).1,?_⟩
    intro χ hχ hsg
    apply heq
    have hx := tw_sign (r := lab (d i) (τ i)) (t := V i) (htau i) χ hsg
    have hy := tw_scale (r := lab (d i) (dual (d i) (τ i)))
      (t := fun g => (lab (d i) (τ i) g⁻¹).transpose) (hd _ _) χ
    exact tw_trans (ht _ _ _ hχ) (tw_trans hy (tw_symm hx))
  intro v a _ hscalar B U D W _ _ _ _ _ r j c f hf hj ha hext
  have H : ∃ ζ : Γ →* kˣ, fin ζ ∧ ((∀ i, ur (V i) v) → ζ = 1) ∧
      ∀ i : I, ∀ g : ↥(Iner v), ζ g.val = (a g)⁻¹ := by
    by_cases h : ∀ i, ur (V i) v
    · refine ⟨1,⟨continuous_const,1,by decide,fun _ => by simp⟩,fun _ => rfl,?_⟩
      intro i g
      let o : Fin (d i) := ⟨0,(hg i).1⟩
      have hx := (hscalar i g).symm.trans (h i g.val g.property)
      have h1 := congrArg (fun M : Matrix (Fin (d i)) (Fin (d i)) k => M o o) hx
      have he : a g = 1 := by
        apply Units.ext
        change ((a g : k) • (1 : Matrix (Fin (d i)) (Fin (d i)) k)) o o =
          (1 : Matrix (Fin (d i)) (Fin (d i)) k) o o at h1
        rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at h1
        exact h1
      simp [he]
    · have hk : (j.comp r).ker ≤ a.ker := by
        intro g h0
        obtain ⟨z,hz,hz'⟩ := hj (r g) h0
        have hz1 : z = 1 := hf (hz'.trans (map_one f).symm)
        exact ha g (by rw [hz,hz1,map_one])
      obtain ⟨θ,hθ⟩ := tw_extend (j.comp r) a hk
      obtain ⟨ζ,hζ,he⟩ := hext θ
      exact ⟨ζ,hζ,fun h' => (h h').elim,fun _ g => (he g).trans (hθ g)⟩
  obtain ⟨ζ,hζ,htriv,hi⟩ := H
  refine ⟨ζ,hζ,htriv,?_,?_⟩
  · intro i R
    have hu : ur R v := by
      intro g hg'
      let g' : ↥(Iner v) := ⟨g,hg'⟩
      change (ζ g'.val : k) • V i g'.val = 1
      rw [hi i g',hscalar i g',smul_smul,Units.inv_mul,one_smul]
    have hw : tw_eq (lab (d i) (tw (d i) (τ i) ζ)) R :=
      tw_trans (ht _ _ _ hζ) (tw_scale (htau i) ζ)
    exact ⟨hu,match_sat _ _ _ v hw hu⟩
  · rintro χ _ ⟨i,hsg⟩ g hgv
    let g' : ↥(Iner v) := ⟨g,hgv⟩
    change χ g'.val * ζ g'.val ^ 2 = 1
    rw [hi i g',tw_scalar (t := V i) (hg i).1 χ hsg g'.val (a g') (hscalar i g'),
      inv_pow,mul_inv_cancel]
