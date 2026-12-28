import Conjectures.EdgePublic.HcRegularColumnTestForSpectralActions.Rep
import Conjectures.EdgePublic.HcRegularColumnTestForSpectralActions.Weights
import Conjectures.EdgePublic.HcRegularColumnTestForSpectralActions.Fusion
import Conjectures.EdgePublic.HcRegularColumnTestForSpectralActions.Faithful

theorem Conjectures.EdgePublic.HcRegularColumnTestForSpectralActions : (by
  classical
  exact ((∀ (S Q : Type) [Group S] [Group Q] [Fintype Q]
      (Z : Subgroup S) (π : S →* Q),
      Z ≤ Subgroup.center S → π.ker = Z → Function.Surjective π →
      (∀ χ : Z →* ℂˣ,
        let ind := {f : S → ℂ | ∀ (z : Z) t, f (z.val*t) = (χ z : ℂ)*f t}
        ∃ U : Submodule ℂ (S → ℂ), (U : Set (S → ℂ)) = ind ∧
          Module.finrank ℂ U = Fintype.card Q ∧ FiniteDimensional ℂ U ∧
          (∃ f ∈ U, f 1 = 1) ∧
          (∀ f ∈ U, ∀ s : S, (fun t => f (t*s)) ∈ U) ∧
          ∀ f ∈ U, ∀ (z : Z) t, f (t*z.val) = (χ z : ℂ)*f t) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : S →* (V ≃ₗ[ℂ] V)) (T : Submodule ℂ V),
        let wt := fun χ : Z →* ℂˣ =>
          ⨅ z : Z, LinearMap.ker ((ρ z.val).toLinearMap-(χ z : ℂ) • LinearMap.id)
        (⨆ χ, wt χ) = ⊤ →
        (∀ g, ∀ x ∈ T, ρ g x ∈ T) →
        Set.Finite {χ | wt χ ≠ ⊥} ∧
        (∀ χ g, ∀ x ∈ wt χ, ρ g x ∈ wt χ) ∧
        (⨆ χ, T ⊓ wt χ) = T ∧
        (∀ χ, Disjoint (wt χ) (⨆ ψ, ⨆ (_ : ψ ≠ χ), wt ψ)) ∧
        ∃ B : Submodule ℂ V, IsCompl T B ∧ ∀ g, ∀ x ∈ B, ρ g x ∈ B) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : S →* (V ≃ₗ[ℂ] V)) (T : Submodule ℂ V),
        (∀ g, ∀ x ∈ T, ρ g x ∈ T) →
        (∀ z : Z, ∃ a : ℂ, ∀ x, ρ z.val x = a • x) →
        ∀ (P : V →ₗ[ℂ] V) (s : Q → S),
          (∀ x, P x ∈ T) → (∀ x ∈ T, P x = x) → (∀ q, π (s q) = q) →
          let A := fun x => (Fintype.card Q : ℂ)⁻¹ •
            ∑ q : Q, ρ (s q) (P (ρ (s q)⁻¹ x))
          (∀ x, A x ∈ T) ∧ (∀ x ∈ T, A x = x) ∧
          (∀ g x, A (ρ g x) = ρ g (A x)) ∧
          ∃ B : Submodule ℂ V, IsCompl T B ∧ ∀ g, ∀ x ∈ B, ρ g x ∈ B) ∧
    ∀ (A J Λ : Type) [DecidableEq A] [DecidableEq J] [AddCommGroup Λ]
      (e : A) (dual : A → A) (d : A → ℕ) (z : A → Λ) (w : J → Λ)
      (N : A → A → A →₀ ℕ) (M : A → J → J →₀ ℕ) (R : Finset A),
      d e = 1 → z e = 0 → (∀ a, 0 < d a) →
      (∀ a, a ∈ R ↔ z a = 0) → Function.Surjective z →
      (∀ a b, N (dual a) b e = if a = b then 1 else 0) →
      (∀ i, M e i = Finsupp.single i 1) →
      (∀ a i j, M a i j ≠ 0 → w j = w i + z a) →
      (∀ a i j, M (dual a) j i = M a i j) →
      (∀ a b i j,
        (M b i).sum (fun k n => n*M a k j) =
        (N a b).sum (fun t n => n*M t i j)) →
      let F := fun j i => ∑ a ∈ R, d a*M a i j
      let H := fun {X : Type} (U V : X →₀ ℕ) => U.sum (fun k m => m*V k)
      let atI := fun (i : J) (U : A →₀ ℕ) => U.sum (fun a m => m • M a i)
      let Hom := fun {X : Type} (U V : X →₀ ℕ) =>
        ∀ x : X, Matrix (Fin (V x)) (Fin (U x)) ℂ
      ∀ i, w i = 0 →
      ∀ act : ∀ U V : A →₀ ℕ, Hom U V →ₗ[ℂ] Hom (atI i U) (atI i V),
      (∀ U j, act U U (fun _ => 1) j = 1) →
      (∀ (U V W : A →₀ ℕ) (f : Hom U V) (g : Hom V W) j,
        act U W (fun a => g a * f a) j = act V W g j * act U V f j) →
      let ff := ∀ U V, Function.Bijective (act U V)
      let ess := ∀ V : J →₀ ℕ, ∃ U, atI i U = V
      (F i i = 1 →
        (∀ a, M a i i = if a = e then 1 else 0) ∧
        (∀ U V, H (atI i U) (atI i V) = H U V) ∧
        (∀ a, ∃ j, M a i = Finsupp.single j 1) ∧
        ff) ∧
      ((∀ j, w j = 0 → 0 < F j i) →
        (∀ j, w j = 0 → ∃ a ∈ R, 0 < M a i j) ∧
        ∀ j, ∃ a k, w k = 0 ∧ 0 < M a j k ∧
          0 < M (dual a) k j ∧ ∃ b, 0 < M b i j) ∧
      ((ff ∧ ess) ↔ (F i i = 1 ∧ (∀ j, w j = 0 → 0 < F j i))) ∧
      ((∃ σ : A ≃ J, σ e = i ∧
        (∀ a, w (σ a) = z a ∧ M a i = Finsupp.single (σ a) 1) ∧
        (∀ U : A →₀ ℕ, ∀ a, atI i U (σ a) = U a) ∧
        (∀ V : J →₀ ℕ, ∃ U, atI i U = V)) ↔
        (F i i = 1 ∧ (∀ j, w j = 0 → 0 < F j i))))) := by
  classical
  constructor
  · intro S Q _ _ _ Z π hz hker hsur
    obtain ⟨a,c⟩ := Col.rep S Q Z π hz hker hsur
    exact ⟨a,Col.weights S Q Z π hz hker hsur c,c⟩
  intro A J Λ _ _ _ e dual d z w N M R hd he hdpos hR hsur hN heM hw hdual hmul F H atI Hom i hi act hid hcomp ff ess
  have fus := Col.fusion A J Λ e dual d z w N M R hd he hdpos hR hsur hN heM hw hdual hmul i hi
  obtain ⟨faith,reflect⟩ := Col.faithful A J Λ e dual d z w N M R hd he hdpos hR hsur hN heM hw hdual hmul i hi act hid hcomp
  have hit (j : J) : 0 < F j i ↔ ∃ a ∈ R, 0 < M a i j := by
    constructor
    · intro h
      obtain ⟨a,ha,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      exact ⟨a,ha,Nat.pos_of_ne_zero (right_ne_zero_of_mul hp)⟩
    · rintro ⟨a,ha,hp⟩
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,ha,mul_pos (hdpos _) hp⟩
  have reach (h : ∀ j, w j = 0 → 0 < F j i) (j : J) :
      ∃ a k, w k = 0 ∧ 0 < M a j k ∧ 0 < M (dual a) k j ∧ ∃ b, 0 < M b i j := by
    obtain ⟨a,ha⟩ := hsur (-w j)
    have hne : N (dual a) a e = 1 := by simp [hN]
    have hpos : 0 < (M a j).sum (fun k n => n*M (dual a) k j) := by
      rw [hmul]
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨e, Finsupp.mem_support_iff.mpr (by simp [hne]), by simp [hne,heM]⟩
    obtain ⟨k,hk,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hmk := Finsupp.mem_support_iff.mp hk
    have hzero : w k = 0 := by rw [hw _ _ _ hmk, ha, add_neg_cancel]
    obtain ⟨b,_,hb⟩ := (hit k).mp (h k hzero)
    have hmk' : 0 < M (dual a) k j := by rw [hdual]; exact Nat.pos_of_ne_zero hmk
    refine ⟨a,k,hzero,Nat.pos_of_ne_zero hmk, hmk',?_⟩
    have hp : 0 < (N (dual a) b).sum (fun t n => n*M t i j) := by
      rw [← hmul]
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k,Finsupp.mem_support_iff.mpr hb.ne',mul_pos hb hmk'⟩
    obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨t,Nat.pos_of_ne_zero (right_ne_zero_of_mul ht)⟩
  have covered (h : ess) : ∀ j, w j = 0 → 0 < F j i := by
    intro j hj
    obtain ⟨U,hU⟩ := h (Finsupp.single j 1)
    have hp : 0 < (atI i U) j := by rw [hU]; simp
    dsimp only [atI] at hp
    rw [Finsupp.sum_apply] at hp
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    have hm : M a i j ≠ 0 := by
      intro h0
      apply ha
      simp [h0]
    exact (hit j).mpr ⟨a,(hR a).mpr (by simpa [hi,hj] using (hw a i j hm).symm),Nat.pos_of_ne_zero hm⟩
  have diag (h : ∀ a, M a i i = if a = e then 1 else 0) : F i i = 1 := by
    dsimp only [F]
    rw [Finset.sum_eq_single_of_mem e ((hR e).mpr he)]
    · simp [h,hd]
    · intro b _ hb
      simp [h,hb]
  have full (hdg : F i i = 1) (h : ∀ j, w j = 0 → 0 < F j i) :
      ∃ σ : A ≃ J, σ e = i ∧
        (∀ a, w (σ a) = z a ∧ M a i = Finsupp.single (σ a) 1) ∧
        (∀ U : A →₀ ℕ, ∀ a, atI i U (σ a) = U a) ∧ ess := by
    obtain ⟨σ,heq,hs,hc⟩ := (fus hdg).2.2
    have onto : Function.Surjective σ := by
      intro j
      obtain ⟨_,_,_,_,_,b,hb⟩ := reach h j
      refine ⟨b,?_⟩
      by_contra hne
      simp [(hs b).2,hne] at hb
    let τ := Equiv.ofBijective σ ⟨σ.injective,onto⟩
    refine ⟨τ,heq,hs,hc,?_⟩
    intro V
    refine ⟨Finsupp.equivCongrLeft τ.symm V,?_⟩
    ext j
    obtain ⟨a,rfl⟩ := onto j
    rw [hc]
    change (Finsupp.equivCongrLeft τ.symm V) a = V (τ a)
    simp
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hdg
    obtain ⟨hd',hp,σ,_,hs,_⟩ := fus hdg
    exact ⟨hd',hp,fun a => ⟨σ a,(hs a).2⟩,faith hp⟩
  · intro h
    exact ⟨fun j hj => (hit j).mp (h j hj),reach h⟩
  · rintro ⟨hf,hs⟩
    exact ⟨diag (reflect hf),covered hs⟩
  · rintro ⟨hdg,h⟩
    obtain ⟨_,_,_,_,hs⟩ := full hdg h
    exact ⟨faith (fus hdg).2.1,hs⟩
  · rintro ⟨σ,heq,hs,_,hsur'⟩
    refine ⟨diag ?_,covered hsur'⟩
    intro a
    rw [(hs a).2, Finsupp.single_apply, ← heq]
    simp
  · rintro ⟨hdg,h⟩
    exact full hdg h
