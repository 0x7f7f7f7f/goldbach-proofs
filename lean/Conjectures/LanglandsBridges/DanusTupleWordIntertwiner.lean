import Mathlib

theorem Conjectures.LanglandsBridges.DanusTupleWordIntertwiner : (by
  classical
  exact
    ∀ (k I n : Type) [Field k] [Fintype n] [DecidableEq n]
      (A B : I → Matrix n n k),
      let word := fun (C : I → Matrix n n k) (w : List I) => (w.map C).prod
      (∀ w, Matrix.trace (word A w) = Matrix.trace (word B w)) →
      Submodule.span k (Set.range (word A)) = ⊤ →
      Submodule.span k (Set.range (word B)) = ⊤ →
      ∃! e : Matrix n n k ≃ₐ[k] Matrix n n k, ∀ i, e (A i) = B i) := by
  classical
  intro k I n _ _ _ A B word tr hA hB
  have generate (C : I → Matrix n n k) (hC : Submodule.span k (Set.range (word C)) = ⊤)
      (P : Matrix n n k → Prop) (hw : ∀ w, P (word C w)) (hz : P 0)
      (ha : ∀ X Y, P X → P Y → P (X + Y))
      (hs : ∀ (c : k) X, P X → P (c • X)) (X : Matrix n n k) : P X := by
    have hx : X ∈ Submodule.span k (Set.range (word C)) := by rw [hC]; trivial
    exact Submodule.span_induction (R := k) (s := Set.range (word C)) (p := fun Y _ => P Y)
      (fun _ ⟨w, hw'⟩ => hw' ▸ hw w) hz (fun x y _ _ => ha x y) (fun c x _ => hs c x) hx
  have sep (C : I → Matrix n n k) (hC : Submodule.span k (Set.range (word C)) = ⊤)
      (X Y : Matrix n n k)
      (h : ∀ w, Matrix.trace (X * word C w) = Matrix.trace (Y * word C w)) : X = Y := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    refine generate C hC (fun Z => Matrix.trace (X * Z) = Matrix.trace (Y * Z)) h ?_ ?_ ?_
    · simp
    · intro Z W hz hw
      rw [mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, hz, hw]
    · intro c Z hz
      rw [mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, hz]
  have cat (C : I → Matrix n n k) (v w : List I) :
      word C (v ++ w) = word C v * word C w := by
    simp [word]
  have pair (v w : List I) :
      Matrix.trace (word A v * word A w) = Matrix.trace (word B v * word B w) := by
    rw [← cat, ← cat, tr]
  have lift : ∀ X : Matrix n n k, ∃ Y : Matrix n n k,
      ∀ w, Matrix.trace (X * word A w) = Matrix.trace (Y * word B w) := by
    refine generate A hA (fun X => ∃ Y : Matrix n n k,
      ∀ w, Matrix.trace (X * word A w) = Matrix.trace (Y * word B w))
      (fun v => ⟨word B v, pair v⟩) ⟨0, by simp⟩ ?_ ?_
    · rintro X Y ⟨U, hu⟩ ⟨V, hv⟩
      refine ⟨U + V, fun w => ?_⟩
      rw [add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, hu, hv]
    · rintro c X ⟨U, hu⟩
      refine ⟨c • U, fun w => ?_⟩
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, hu]
  choose f hf using lift
  let F : Matrix n n k →ₗ[k] Matrix n n k :=
    { toFun := f
      map_add' := by
        intro X Y
        apply sep B hB
        intro w
        change Matrix.trace (f (X + Y) * word B w) = Matrix.trace ((f X + f Y) * word B w)
        rw [← hf, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, hf, hf]
      map_smul' := by
        intro c X
        apply sep B hB
        intro w
        change Matrix.trace (f (c • X) * word B w) = Matrix.trace ((c • f X) * word B w)
        rw [← hf, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, hf] }
  have hF (X : Matrix n n k) (w : List I) :
      Matrix.trace (X * word A w) = Matrix.trace (F X * word B w) := hf X w
  have fw (v : List I) : F (word A v) = word B v :=
    sep B hB _ _ fun w => (hF _ w).symm.trans (pair v w)
  have inj : Function.Injective F := by
    intro X Y e
    apply sep A hA
    intro w
    rw [hF, hF Y, e]
  have one : F 1 = 1 := by simpa [word] using fw []
  have mul (X Y : Matrix n n k) : F (X * Y) = F X * F Y := by
    refine generate A hA (fun Z => F (X * Z) = F X * F Z) ?_ ?_ ?_ ?_ Y
    · intro v
      rw [fw]
      apply sep B hB
      intro w
      rw [← hF, mul_assoc, mul_assoc, ← cat, ← cat, hF]
    · simp
    · intro U V hu hv
      rw [mul_add, map_add, hu, hv, map_add, mul_add]
    · intro c U hu
      rw [mul_smul_comm, map_smul, hu, map_smul, mul_smul_comm]
  let e := AlgEquiv.ofLinearEquiv (LinearEquiv.ofInjectiveEndo F inj) one mul
  refine ⟨e, ?_, ?_⟩
  · intro i
    change F (A i) = B i
    simpa [word] using fw [i]
  · intro g hg
    apply AlgEquiv.ext
    refine generate A hA (fun X => g X = F X) ?_ ?_ ?_ ?_
    · intro v
      rw [fw]
      induction v with
      | nil => simp [word]
      | cons i v ih =>
        change g (A i * word A v) = B i * word B v
        rw [map_mul, hg, ih]
    · simp
    · intro U V hu hv
      rw [map_add, map_add, hu, hv]
    · intro c U hu
      rw [map_smul, map_smul, hu]
