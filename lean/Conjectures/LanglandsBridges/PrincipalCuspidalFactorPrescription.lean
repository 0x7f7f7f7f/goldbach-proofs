import Mathlib

set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.PrincipalCuspidalFactorPrescription : (by
  classical
  exact
    ∀ (M V I X : Type) [Group M] [AddCommGroup V] [Module ℂ V]
      [Fintype I] [DecidableEq I] (D : I → Type) [∀ i, Group (D i)]
      (K : Subgroup M) (U : ∀ i, Subgroup (D i))
      (d : (∀ i, D i) →* M) (a : ∀ i, M →* MulAut (D i))
      (W : ∀ i, Submodule ℂ (D i → ℂ))
      (R : M →* Module.End ℂ V) (P : V →ₗ[ℂ] (M → ℂ))
      (S : X → Module.End ℂ V) (t : X → ℂ)
      (F : X → Finset M) (c : X → M → ℂ)
      (ip : V → V → ℂ) (adj : X → Module.End ℂ V),
      let B := ∀ i, D i
      let act := fun m (x : B) i => a i m (x i)
      let level := fun m (v : V) => ∀ k ∈ K, R (m*k*m⁻¹) v = v
      let fixD := fun m (f : B → ℂ) =>
        ∀ x g : B, ((∀ i, g i ∈ U i) → f (x * act m g) = f x)
      let part := fun m i (f : D i → ℂ) =>
        f ∈ W i ∧ ∀ x g, (g ∈ U i → f (x * (a i m) g) = f x)
      let tensor := fun f : ∀ i, D i → ℂ => fun x : B => ∏ i, f i (x i)
      let allD := Submodule.span ℂ {h : B → ℂ | ∃ f : ∀ i, D i → ℂ,
        (∀ i, f i ∈ W i) ∧ h = tensor f}
      let cut := fun v : V => P v ∘ d
      let joint := fun v : V => level 1 v ∧ P v ≠ 0 ∧
        ∀ j m, (∑ g ∈ F j, c j g * P v (m*g)) = t j * P v m
      let A := fun j => S j - t j • (1 : Module.End ℂ V)
      (∀ x m, d (act m x) = m * d x * m⁻¹) →
      (∀ g x v, P (R g v) x = P v (x*g)) →
      (∀ m v, (level m v → cut v ∈ allD ∧ fixD m (cut v))) →
      (∀ m f, (f ∈ allD → fixD m f → ∃ v, level m v ∧ cut v = f)) →
      (∀ v, ip v 0 = 0 ∧ (ip v v = 0 → v = 0)) →
      (∀ j x y, ip (A j x) y = ip x (adj j y)) →
      (∀ j x, ip (A j x) (A j x) = ip (adj j x) (adj j x)) →
      (∀ v j, (level 1 v → ∃ n : ℕ, 0 < n ∧ (A j ^ n) v = 0)) →
      (∀ v j m, (level 1 v →
        P (S j v) m = ∑ g ∈ F j, c j g * P v (m*g))) →
      (∀ f : ∀ i, D i → ℂ, ((∀ i, part 1 i (f i) ∧ f i ≠ 0) →
        ∃ v, joint v ∧ cut v = tensor f)) ∧
      ((∃ v, level 1 v ∧ P v ≠ 0) ↔
        (∃ m, ∀ i, ∃ f : D i → ℂ, part m i f ∧ f ≠ 0)) ∧
      ((∃ v, joint v) ↔ (∃ m, ∀ i, ∃ f : D i → ℂ, part m i f ∧ f ≠ 0))) := by
  classical
  intro M V I X _ _ _ _ _ D _ K U d a W R P S t F c ip adj B act level fixD part tensor allD cut joint A hd hp hcut lift hip ha hn hnil hs
  have eigen (j : X) (x : V) (h : level 1 x) : A j x = 0 := by
    have down (y : V) (hy : A j (A j y) = 0) : A j y = 0 := by
      have h' : adj j (A j y) = 0 := by
        apply (hip _).2
        rw [← hn,hy,(hip 0).1]
      apply (hip _).2
      rw [ha,h',(hip _).1]
    obtain ⟨n,hn',h0⟩ := hnil x j h
    clear h
    induction n with
    | zero =>
      omega
    | succ n ih =>
      cases n with
      | zero => simpa using h0
      | succ n =>
        apply ih (by omega)
        rw [pow_succ',mul_apply_eq_comp]
        apply down
        rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_apply_eq_comp] at h0
        exact h0
  have toJ (v : V) (h : level 1 v) (hne : P v ≠ 0) : joint v := by
    refine ⟨h,hne,?_⟩
    intro j m
    have he : S j v = t j • v := sub_eq_zero.mp (eigen j v h)
    rw [← hs v j m h,he,map_smul]
    rfl
  have make (m : M) (f : ∀ i, D i → ℂ) (H : ∀ i, part m i (f i) ∧ f i ≠ 0) :
      ∃ v, level m v ∧ P v ≠ 0 ∧ cut v = tensor f := by
    have hm : tensor f ∈ allD := Submodule.subset_span ⟨f,fun i => (H i).1.1,rfl⟩
    have hf : fixD m (tensor f) := by
      intro x g hg
      refine Finset.prod_congr rfl ?_
      intro i _
      exact (H i).1.2 (x i) (g i) (hg i)
    obtain ⟨v,hv,he⟩ := lift m (tensor f) hm hf
    refine ⟨v,hv,?_,he⟩
    have hx (i : I) : ∃ z, f i z ≠ 0 := Function.ne_iff.mp (H i).2
    choose x hx using hx
    intro h0
    have hpr : tensor f x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact hpr (by rw [← he]; simp [cut,h0])
  have eq : (∃ v, level 1 v ∧ P v ≠ 0) ↔
        (∃ m, ∀ i, ∃ f : D i → ℂ, part m i f ∧ f ≠ 0) := by
    constructor
    · rintro ⟨v,hv,hne⟩
      obtain ⟨m,hm⟩ := Function.ne_iff.mp hne
      let w := R m v
      have hw : level m w := by
        intro k hk
        have e : R k v = v := by simpa using hv k hk
        dsimp only [w]
        rw [← mul_apply_eq_comp,← map_mul,show m*k*m⁻¹*m = m*k by group,map_mul,mul_apply_eq_comp,e]
      obtain ⟨ha',hb'⟩ := hcut m w hw
      refine ⟨m,?_⟩
      intro i
      let put := fun z : D i => Function.update (1:B) i z
      refine ⟨fun z => cut w (put z),⟨?_,?_⟩,?_⟩
      · refine Submodule.span_induction (p := fun f _ => (fun z => f (put z)) ∈ W i) ?_ ?_ ?_ ?_ ha'
        · rintro _ ⟨f,hf,rfl⟩
          let r := ∏ j ∈ Finset.univ.erase i, f j 1
          have e : (fun z => tensor f (put z)) = r • f i := by
            funext z
            unfold tensor
            rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),Pi.smul_apply,smul_eq_mul]
            congr 1
            · apply Finset.prod_congr rfl
              intro j hj
              simp [put,B,(Finset.mem_erase.mp hj).1]
            · simp [put]
          rw [e]
          exact (W i).smul_mem _ (hf i)
        · exact (W i).zero_mem
        · intro f g _ _ hf hg
          exact (W i).add_mem hf hg
        · intro c f _ hf
          exact (W i).smul_mem c hf
      · intro x g hg
        have hu (j) : put g j ∈ U j := by
          by_cases h : j = i
          · subst j; simpa [put] using hg
          · simp [put,B,h]
        have e : put (x * (a i m) g) = put x * act m (put g) := by
          funext j
          by_cases h : j = i
          · subst j; simp [put,B,act]
          · simp [put,B,act,h]
        exact (congrArg (cut w) e).trans (hb' _ _ hu)
      · intro h0
        have e : put 1 = 1 := by simp [put]
        have hz : P v m = 0 := by
          have he := congrFun h0 1
          simpa [e,cut,w,hp] using he
        exact hm hz
    · rintro ⟨m,h⟩
      choose f hf using h
      obtain ⟨v,hv,hne,_⟩ := make m f hf
      refine ⟨R m⁻¹ v,?_,?_⟩
      · intro k hk
        rw [one_mul,inv_one,mul_one,← mul_apply_eq_comp,← map_mul,
          show k*m⁻¹ = m⁻¹*(m*k*m⁻¹) by group,map_mul,mul_apply_eq_comp,hv k hk]
      · intro h0
        apply hne
        funext y
        have he := congrFun h0 (y*m)
        simpa [hp,mul_assoc] using he
  refine ⟨?_,eq,?_,?_⟩
  · intro f hf
    obtain ⟨v,hv,hne,he⟩ := make 1 f hf
    exact ⟨v,toJ v hv hne,he⟩
  · rintro ⟨v,hv,hne,_⟩
    exact eq.mp ⟨v,hv,hne⟩
  · intro h
    obtain ⟨v,hv,hne⟩ := eq.mpr h
    exact ⟨v,toJ v hv hne⟩
