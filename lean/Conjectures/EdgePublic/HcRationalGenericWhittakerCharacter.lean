import Mathlib

private theorem powers51 (F L : Type) [Field F] [Infinite F] [Field L] [Algebra F L]
    (S : Finset ℤ) (b : ℤ → L)
    (h : ∀ t : Fˣ, ∑ i ∈ S, algebraMap F L (t : F) ^ i * b i = 0) :
    ∀ i ∈ S, b i = 0 := by
  let f : ℤ → Fˣ →* L := fun i =>
    { toFun := fun t => algebraMap F L (t : F) ^ i
      map_one' := by simp
      map_mul' := by intros; simp [mul_zpow] }
  have sep : ∀ i j : ℤ, j < i → f i ≠ f j := by
    intro i j hij he
    have hp := Polynomial.finite_setOfPred_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (show 0 < (i-j).toNat by omega) (1 : F))
    obtain ⟨x, hx⟩ := (hp.insert 0).exists_notMem
    have hn : x ≠ 0 := fun e => hx (Or.inl e)
    have eq : algebraMap F L x ^ i = algebraMap F L x ^ j :=
      DFunLike.congr_fun he (Units.mk0 x hn)
    have hx1 : x ^ (i-j).toNat = 1 := by
      apply (algebraMap F L).injective
      rw [map_pow, map_one, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
        zpow_sub₀ (by simp [hn]), eq, div_self (zpow_ne_zero _ (by simp [hn]))]
    apply hx
    right
    simp [Polynomial.IsRoot, hx1]
  have hi : Function.Injective f := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun a => sep i j a e)
      (le_of_not_gt fun a => sep j i a e.symm)
  apply linearIndependent_iff'.mp ((linearIndependent_monoidHom Fˣ L).comp f hi) S b
  funext t
  simpa [Finset.sum_apply, f, mul_comm] using h t

set_option maxHeartbeats 8000000 in
theorem Conjectures.EdgePublic.HcRationalGenericWhittakerCharacter : (by
  classical
  exact ((∀ (Γ:Type) [Group Γ] (r p l:ℕ)
 (cor:Fin p → (Fin r → ℤ)) (root:Fin l → (Fin r → ℤ) →ₗ[ℤ] ℤ)
 (pick:Fin l → Fin p) (s:Fin l → (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
 (perm:Fin l → Equiv.Perm (Fin p))
 (σ:Γ →* (Module.End ℤ (Fin r → ℤ))ˣ) (act:Γ →* Equiv.Perm (Fin p)),
 let d:=∑ i,cor i
 (∀ j,cor (pick j)≠0) →
 (∀ j x,s j x=x-root j x • cor (pick j)) →
 (∀ j,perm j (pick j)=pick j) →
 (∀ j i,s j (cor i)=if i=pick j then -cor i else cor (perm j i)) →
 (∀ g i,(σ g:Module.End ℤ (Fin r → ℤ)) (cor i)=cor (act g i)) →
 (∀ g,(σ g:Module.End ℤ (Fin r → ℤ)) d=d) ∧
 (∀ j,root j d=2) ∧
 ∀ a:Fin l → ℕ,(∑ j,(a j:ℤ) • root j) d=2*∑ j,(a j:ℤ)) ∧
(∀ (F L:Type) [Field F] [Infinite F] [Field L] [Algebra F L]
 [FiniteDimensional F L] [IsGalois F L] (r n:ℕ)
 (G:Subgroup (Matrix (Fin n) (Fin n) F)ˣ)
 (U:Subgroup (Matrix (Fin n) (Fin n) L)ˣ)
 (σ:(L ≃ₐ[F] L) →* (Module.End ℤ (Fin r → ℤ))ˣ)
 (d:Fin r → ℤ) (co:(Fin r → ℤ) → Lˣ →* (Matrix (Fin n) (Fin n) L)ˣ)
 (S:Finset ℤ) (a:ℤ → Matrix (Fin n) (Fin n) L),
 let incl:=Matrix.GeneralLinearGroup.map (algebraMap F L)
 let unit:Fˣ →* Lˣ:=Units.map (algebraMap F L).toMonoidHom
 (∀ τ,(σ τ:Module.End ℤ (Fin r → ℤ)) d=d) →
 (∀ (τ:L ≃ₐ[F] L) v t,((co v (unit t):Matrix (Fin n) (Fin n) L).map τ)=
   (co ((σ τ:Module.End ℤ (Fin r → ℤ)) v) (unit t):Matrix (Fin n) (Fin n) L)) →
 (∀ g,(incl g∈U ↔ g∈G)) → (∀ t,co d t∈U) →
 (∀ t:Lˣ,(co d t:Matrix (Fin n) (Fin n) L)=∑ j∈S,(t:L)^j • a j) →
 ∃ (μ:Fˣ →* G) (c:ℤ → Matrix (Fin n) (Fin n) F),
 (∀ t:Fˣ,incl (μ t).val=co d (unit t)) ∧
 (∀ ν:Fˣ →* G,(∀ t:Fˣ,incl (ν t).val=co d (unit t)) → ν=μ) ∧
 (∀ j∈S,a j=(c j).map (algebraMap F L)) ∧
 ∀ t:Fˣ,((μ t).val:Matrix (Fin n) (Fin n) F)=∑ j∈S,(t:F)^j • c j) ∧
(∀ (F K:Type) [Field F] [Infinite F] [Field K] [Algebra F K]
 (n m:ℕ) (slot:Fin m → (Fin n → K) →ₗ[K] K),
 (∀ i,slot i≠0) → ∃ E:Fin n → F,
 ∀ i,slot i (fun j => algebraMap F K (E j))≠0) ∧
(∀ (F K Γ M:Type) [Field F] [Field K] [Algebra F K] [Group Γ]
 [AddCommGroup M] [Module F M] (I:Type) [Nonempty I]
 (act:Γ →* Equiv.Perm I) (gal:Γ →* (K ≃ₐ[F] K))
 (slot:I → M →ₗ[F] K),
 (∀ i j:I,∃ g:Γ,act g i=j) →
 Function.Injective (fun x:M => fun i => slot i x) →
 (∀ g i x,slot (act g i) x=gal g (slot i x)) →
 ∀ i,Function.Injective (slot i)) ∧
(∀ (F N:Type) [Field F] [Group N] (n a r:ℕ) (m p:Fin r → ℕ)
 (ρ:N →* (Matrix (Fin a) (Fin a) F)ˣ)
 (proj:Matrix (Fin a) (Fin a) F →ₗ[F] (Fin n → F))
 (pr:(Fin n → F) →ₗ[F] (∀ j:Fin r,Fin (p j) → F))
 (higher:Submodule F (Fin n → F))
 (pair:∀ j:Fin r,(Fin (m j) → F) ≃ₗ[F] ((Fin (p j) → F) →ₗ[F] F))
 (u:∀ j:Fin r,(Fin (p j) → F) → N) (ψ:F →+ Additive ℂˣ),
 let θ:=fun g:N => proj ((ρ g:Matrix (Fin a) (Fin a) F)-1)
 let B:=fun (E:∀ j:Fin r,Fin (m j) → F) (X:∀ j:Fin r,Fin (p j) → F) =>
   ∑ j,pair j (E j) (X j)
 (∃ t:F,ψ t≠0) → higher≤LinearMap.ker pr →
 (∀ g h,θ (g*h)-θ g-θ h∈higher) →
 (∀ j X,pr (θ (u j X))=Pi.single j X) →
 (∀ E:∀ j:Fin r,Fin (m j) → F,
   ∃ χ:N →* ℂˣ,(∀ g,χ g=Additive.toMul (ψ (B E (pr (θ g))))) ∧
   (∀ j,E j≠0 → ∃ X,χ (u j X)≠1)) ∧
 (∀ ell:(∀ j:Fin r,Fin (p j) → F) →ₗ[F] F,
   (∀ j,∃ X,ell (Pi.single j X)≠0) →
   ∃! E:∀ j:Fin r,Fin (m j) → F,
     (∀ j,E j≠0) ∧ ∀ X,ell X=B E X) ∧
 ∀ E E':∀ j:Fin r,Fin (m j) → F,
 (∀ g:N,ψ (B E (pr (θ g)))=ψ (B E' (pr (θ g)))) → E=E') ∧
∀ (N V W:Type) [Group N] [AddCommGroup V] [Module ℂ V]
 [AddCommGroup W] [Module ℂ W] (ρ:N →* (V ≃ₗ[ℂ] V)) (χ:N →* ℂˣ),
 let rel:=Submodule.span ℂ {w:V | ∃ n:N,∃ v:V,w=ρ n v-(χ n:ℂ) • v}
 let Q:=V ⧸ rel
 (∀ T:V →ₗ[ℂ] W,((∀ n v,T (ρ n v)=(χ n:ℂ) • T v) ↔
   (∃! S:Q →ₗ[ℂ] W,S.comp rel.mkQ=T))) ∧
 ∀ (deep:ℕ → Submodule ℂ V) (coeff:ℂ),
 (∀ s,FiniteDimensional ℂ (deep s)) →
 (∃ s₀:ℕ,∀ s≥s₀,(Module.finrank ℂ (deep s):ℂ)=coeff) →
 (∃ s₀:ℕ,∀ s≥s₀,Function.Bijective (rel.mkQ.comp (deep s).subtype)) →
 FiniteDimensional ℂ Q ∧ (Module.finrank ℂ Q:ℂ)=coeff)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ _ r p l cor root pick s perm σ act d hn hs hf hc hg
    have hd : ∀ j, root j d = 2 := by
      intro j
      have e : s j d = d - (2:ℤ) • cor (pick j) := by
        unfold d
        rw [map_sum, ← Equiv.sum_comp (perm j) cor] -- rearrange the second sum
        have a : ∀ i, s j (cor i) = cor (perm j i) -
            (if i = pick j then (2:ℤ) • cor (pick j) else 0) := by
          intro i
          rw [hc]
          split
          · subst i
            rw [hf, two_smul]
            abel
          · simp
        simp_rw [a]
        rw [Finset.sum_sub_distrib]
        simp
      rw [hs] at e
      exact smul_left_injective ℤ (hn j) (sub_right_inj.mp e)
    refine ⟨?_, hd, ?_⟩
    · intro g
      unfold d
      rw [map_sum]
      simp_rw [hg]
      exact Equiv.sum_comp (act g) cor
    · intro a
      simp [LinearMap.sum_apply, hd, Finset.mul_sum, mul_comm]
  · intro F L _ _ _ _ _ _ r n G U σ d co S a incl unit hd he hG hU hsum
    have fixed (t : Fˣ) (τ : L ≃ₐ[F] L) :
        (co d (unit t) : Matrix (Fin n) (Fin n) L).map τ = (co d (unit t) : Matrix (Fin n) (Fin n) L) := by
      rw [he, hd]
    have hc (j : ℤ) (x y : Fin n) : ∃ z : F,
        j ∈ S → algebraMap F L z = a j x y := by
      by_cases hj : j ∈ S
      · suffices a j x y ∈ Set.range (algebraMap F L) by
          obtain ⟨z,hz⟩ := this
          exact ⟨z, fun _ => hz⟩
        apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
        intro τ
        apply sub_eq_zero.mp
        refine powers51 F L S (fun i => τ (a i x y) - a i x y) ?_ j hj
        intro t
        have e := congrArg (fun M : Matrix (Fin n) (Fin n) L => M x y) (fixed t τ)
        rw [hsum] at e
        change τ ((∑ i ∈ S, (algebraMap F L (t:F))^i • a i) x y) =
          (∑ i ∈ S, (algebraMap F L (t:F))^i • a i) x y at e
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
          map_mul, map_zpow₀, AlgEquiv.commutes] at e
        simp only [mul_sub, Finset.sum_sub_distrib, e, sub_self]
      · exact ⟨0, fun h => (hj h).elim⟩
    choose z hz using hc
    let c := fun j => Matrix.of (z j)
    have ca : ∀ j ∈ S, a j = (c j).map (algebraMap F L) := by
      intro j hj
      ext x y
      exact (hz j x y hj).symm
    let A := fun t : Fˣ => ∑ j ∈ S, (t:F)^j • c j
    let φ := (algebraMap F L).mapMatrix (m := Fin n)
    have inj : Function.Injective φ := by
      intro X Y e
      ext x y
      exact (algebraMap F L).injective (congrArg (fun M : Matrix (Fin n) (Fin n) L => M x y) e)
    have ha (t : Fˣ) : φ (A t) = (co d (unit t) : Matrix (Fin n) (Fin n) L) := by
      rw [hsum]
      unfold A
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ca i hi]
      ext x y
      change algebraMap F L ((t:F)^i * c i x y) =
        algebraMap F L (t:F)^i * algebraMap F L (c i x y)
      rw [map_mul, map_zpow₀]
    have inv (t v : Fˣ) (h : t*v = 1) : A t * A v = 1 := by
      apply inj
      rw [map_mul, ha, ha, map_one, ← Units.val_mul, ← map_mul, ← map_mul, h]
      simp
    let g : Fˣ → (Matrix (Fin n) (Fin n) F)ˣ := fun t =>
      ⟨A t, A t⁻¹, inv _ _ (mul_inv_cancel t), inv _ _ (inv_mul_cancel t)⟩
    have ig (t) : incl (g t) = co d (unit t) := Units.ext (ha t)
    let m : Fˣ → G := fun t => ⟨g t, (hG _).mp (by rw [ig]; exact hU _)⟩
    have ii : Function.Injective incl := fun _ _ e => Units.ext (inj (congrArg Units.val e))
    have hm : ∀ t v, m (t*v) = m t * m v := by
      intro t v
      apply Subtype.ext
      apply ii
      change incl (g (t*v)) = incl (g t * g v)
      rw [map_mul, ig, ig, ig, map_mul, map_mul]
    refine ⟨MonoidHom.mk' m hm, c, ig, ?_, ca, fun t => rfl⟩
    intro ν hν
    exact MonoidHom.ext fun t => Subtype.ext (ii ((hν t).trans (ig t).symm))
  · intro F K _ _ _ _ n m slot hn
    let f : (Fin n → F) →ₗ[F] (Fin n → K) :=
      { toFun := fun x j => algebraMap F K (x j)
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp [Algebra.smul_def] }
    let p := fun i => LinearMap.ker (((slot i).restrictScalars F).comp f)
    suffices ∀ i, p i ≠ ⊤ from Submodule.exists_forall_notMem_of_forall_ne_top p this
    intro i he
    apply hn i
    have h (j : Fin n) : slot i (Pi.single j 1) = 0 := by
      have e : Pi.single j (1: F) ∈ p i := by rw [he]; trivial
      change slot i (f (Pi.single j 1)) = 0 at e
      convert e using 2
      ext k
      by_cases h : k = j <;> simp [f, h]
    apply LinearMap.ext
    intro x
    have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → K) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp [h]
  · intro F K Γ M _ _ _ _ _ _ I _ act gal slot ht hi he i x y h
    apply hi
    funext j
    obtain ⟨g,rfl⟩ := ht i j
    simp only [he, h]
  · intro F N _ _ n a r m p ρ proj pr higher pair u ψ θ B hψ hk hm hu
    obtain ⟨t,ht⟩ := hψ
    have detect (j) (e : Fin (m j) → F) (hn : e ≠ 0) :
        ∃ X, ψ (pair j e X) ≠ 0 := by
      obtain ⟨X,hX⟩ := LinearMap.surjective_of_ne_zero
        (show pair j e ≠ 0 by simpa using hn) t
      exact ⟨X, by rwa [hX]⟩
    have single (E : ∀ j : Fin r, Fin (m j) → F) (j) (X : Fin (p j) → F) :
        B E (Pi.single j X) = pair j (E j) X := by
      unfold B
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ h
        simp [Pi.single_eq_of_ne h]
      · simp
    refine ⟨?_, ?_, ?_⟩
    · intro E
      let f := fun g => Additive.toMul (ψ (B E (pr (θ g))))
      have mul : ∀ g h, f (g*h) = f g * f h := by
        intro g h
        have e := LinearMap.mem_ker.mp (hk (hm g h))
        rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add'] at e
        simp [f, e, B, Finset.prod_mul_distrib]
      refine ⟨MonoidHom.mk' f mul, fun _ => rfl, ?_⟩
      intro j hn
      obtain ⟨X,hX⟩ := detect j (E j) hn
      refine ⟨X, ?_⟩
      change ψ (B E (pr (θ (u j X)))) ≠ 0
      rwa [hu, single]
    · intro ell hell
      let l := fun j => ell.comp (LinearMap.single F (fun k => Fin (p k) → F) j)
      let E := fun j => (pair j).symm (l j)
      have he (j) (X : Fin (p j) → F) : pair j (E j) X = ell (Pi.single j X) := by
        unfold E
        rw [LinearEquiv.apply_symm_apply]
        rfl
      refine ⟨E, ⟨?_, ?_⟩, ?_⟩
      · intro j h
        obtain ⟨X,hX⟩ := hell j
        apply hX
        rw [← he, h]
        simp
      · intro X
        unfold B
        simp_rw [he]
        rw [← map_sum]
        congr 1
        funext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro i _ hi
          exact Pi.single_eq_of_ne (Ne.symm hi) _
        · simp
      · intro Y h
        funext j
        apply (pair j).injective
        apply LinearMap.ext
        intro X
        rw [he, h.2, single]
    · intro E E' he
      funext j
      apply sub_eq_zero.mp
      by_contra hn
      obtain ⟨X,hX⟩ := detect j _ hn
      have eq := he (u j X)
      rw [hu, single, single] at eq
      apply hX
      rw [map_sub, LinearMap.sub_apply, map_sub, eq, sub_self]
  · intro N V W _ _ _ _ _ ρ χ rel Q
    constructor
    · intro T
      constructor
      · intro ht
        have h : rel ≤ LinearMap.ker T := by
          apply Submodule.span_le.mpr
          rintro _ ⟨n,v,rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, ht, sub_self]
        refine ⟨rel.liftQ T h, rel.liftQ_mkQ T h, ?_⟩
        intro S hs
        apply LinearMap.ext
        intro x
        obtain ⟨v,rfl⟩ := rel.mkQ_surjective x
        exact DFunLike.congr_fun hs v
      · rintro ⟨S, rfl, _⟩ n v
        have h : ρ n v - (χ n:ℂ) • v ∈ rel := Submodule.subset_span ⟨n,v,rfl⟩
        have e : rel.mkQ (ρ n v - (χ n:ℂ) • v) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr h
        rw [map_sub, map_smul, sub_eq_zero] at e
        rw [LinearMap.comp_apply, e, map_smul, LinearMap.comp_apply]
    · intro deep coeff hd hr hb
      obtain ⟨i,hi⟩ := hr
      obtain ⟨j,hj⟩ := hb
      let e := LinearEquiv.ofBijective _ (hj (max i j) (le_max_right _ _))
      have := hd (max i j)
      refine ⟨Module.Finite.of_surjective _ e.surjective, ?_⟩
      exact (congrArg Nat.cast e.finrank_eq.symm).trans (hi _ (le_max_left _ _))
