import Mathlib

theorem Conjectures.LanglandsBridges.DanusTensorGeneralizedScalar : (by
  classical
  exact
    ∀ (I : Type) [Fintype I] (V : I → Type)
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (T : ∀ i, Module.End ℂ (V i)) (c : I → ℂ),
      (∀ i, IsNilpotent (T i - c i • (1 : Module.End ℂ (V i)))) →
      IsNilpotent (PiTensorProduct.map T -
        (∏ i, c i) • (1 : Module.End ℂ (PiTensorProduct ℂ V)))) := by
  intro I _ V _ _ T c hT
  classical
  let E := Module.End ℂ (PiTensorProduct ℂ V)
  let F : Finset I → ∀ i, Module.End ℂ (V i) := fun s i => if i ∈ s then T i else 1
  let one : ∀ i, Module.End ℂ (V i) → E := fun i f => PiTensorProduct.map (Function.update (1 : ∀ i, Module.End ℂ (V i)) i f)
  have hone_mul : ∀ i f g, one i (f * g) = one i f * one i g := by
    intro i f g
    simp only [one]
    rw [← PiTensorProduct.map_mul]
    congr 1; funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hone_nil : ∀ i f, IsNilpotent f → IsNilpotent (one i f) := by
    rintro i f ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ∀ m, one i f ^ m = one i (f ^ m) := by
      intro m
      induction m with
      | zero => simp only [pow_zero, one]; exact (PiTensorProduct.map_one.symm.trans (by congr 1; exact (Function.update_eq_self i (1 : ∀ i, Module.End ℂ (V i))).symm))
      | succ m ih => rw [pow_succ, pow_succ, ih, hone_mul]
    rw [this, hn]
    exact (PiTensorProduct.mapMultilinear ℂ V V).map_update_zero _ i
  have key : ∀ s : Finset I, IsNilpotent (PiTensorProduct.map (F s) -
      (∏ i ∈ s, c i) • (1 : E)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : F ∅ = fun _ => 1 := by funext i; simp [F]
      rw [this, PiTensorProduct.map_one]; simp
    | insert i s hi ih =>
      have hF : PiTensorProduct.map (F (insert i s)) = one i (T i) * PiTensorProduct.map (F s) := by
        simp only [one]
        rw [← PiTensorProduct.map_mul]
        congr 1; funext j
        by_cases h : j = i
        · subst h; simp [F, hi]
        · simp [F, h]
      have hcomm : Commute (one i (T i)) (PiTensorProduct.map (F s)) := by
        change _ * _ = _ * _
        simp only [one]
        rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
        congr 1; funext j
        by_cases h : j = i
        · subst h; simp [F, hi]
        · simp [h]
      have hsplit : one i (T i) - c i • (1 : E) = one i (T i - c i • 1) := by
        have e1 : one i (c i • 1) = c i • (1 : E) := by
          simp only [one]
          rw [PiTensorProduct.map_update_smul]
          congr 1
          exact (congrArg PiTensorProduct.map (Function.update_eq_self i (1 : ∀ i, Module.End ℂ (V i)))).trans PiTensorProduct.map_one
        have e2 : one i (T i) = one i (T i - c i • 1) + one i (c i • 1) := by
          simp only [one]
          rw [← PiTensorProduct.map_update_add, sub_add_cancel]
        rw [e2, e1, add_sub_cancel_right]
      rw [hF, Finset.prod_insert hi]
      set A := one i (T i)
      set B := PiTensorProduct.map (F s)
      set d := ∏ i ∈ s, c i
      have e : A * B - (c i * d) • (1 : E) = (A - c i • 1) * B + c i • (B - d • 1) := by
        rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]; abel
      rw [e]
      have hN : IsNilpotent (A - c i • 1) := by rw [hsplit]; exact hone_nil i _ (hT i)
      have hc1 : Commute (A - c i • 1) B := hcomm.sub_left ((Commute.one_left B).smul_left _)
      have h1 : IsNilpotent ((A - c i • 1) * B) := hc1.isNilpotent_mul_right hN
      have h2 : IsNilpotent (c i • (B - d • 1)) := ih.smul _
      refine Commute.isNilpotent_add ?_ h1 h2
      have hc2 : Commute (A - c i • 1) (B - d • 1) := hc1.sub_right ((Commute.one_right _).smul_right _)
      have hc3 : Commute B (B - d • 1) := (Commute.refl B).sub_right ((Commute.one_right _).smul_right _)
      exact (hc2.mul_left hc3).smul_right _
  have : F Finset.univ = T := by funext i; simp [F]
  simpa only [this] using key Finset.univ
