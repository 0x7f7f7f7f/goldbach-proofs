import Mathlib

namespace Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients

private theorem separatesPoints {R : Type} [CommRing R] (h : ℕ)
    (ψ : R →+ Additive ℂˣ) (hψ : ∀ x : R, x ≠ 0 → ∃ y : R, ψ (x * y) ≠ 0)
    (b c : Fin h → R)
    (he : ∀ a : Fin h → R, ψ (∑ i, a i * b i) = ψ (∑ i, a i * c i)) : b = c := by
  have hz (a : Fin h → R) : ψ (∑ i, a i * (b - c) i) = 0 := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, map_sub, sub_eq_zero]
    exact he a
  apply sub_eq_zero.mp
  funext i
  change (b - c) i = 0
  by_contra hi
  obtain ⟨r, hr⟩ := hψ _ hi
  apply hr
  rw [mul_comm]
  simpa [Pi.single_apply, ite_mul] using hz (Pi.single i r)

private theorem perfectPairing {R : Type} [CommRing R] [Fintype R] (h : ℕ)
    (ψ : R →+ Additive ℂˣ) (hψ : ∀ x : R, x ≠ 0 → ∃ y : R, ψ (x * y) ≠ 0) :
    ∀ χ : (Fin h → R) →+ Additive ℂˣ, ∃! b : Fin h → R,
      ∀ a : Fin h → R, χ a = ψ (∑ i, a i * b i) := by
  let A := Fin h → R
  let Φ : A → (A →+ Additive ℂˣ) := fun b =>
    { toFun := fun a => ψ (∑ i, a i * b i)
      map_zero' := by simp [A]
      map_add' := by
        intro a a'
        simp only [A, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add] }
  have hinj : Function.Injective Φ := fun b c e =>
    separatesPoints h ψ hψ b c (fun a => DFunLike.congr_fun e a)
  let asChar : (A →+ Additive ℂˣ) → AddChar A ℂ := fun χ =>
    (Units.coeHom ℂ).compAddChar (AddChar.toAddMonoidHomEquiv.symm χ)
  have hcoe : Function.Injective asChar :=
    ((Units.coeHom ℂ).compAddChar_injective_right Units.coeHom_injective).comp
      AddChar.toAddMonoidHomEquiv.symm.injective
  have hcomp := hcoe.comp hinj
  have hbij : Function.Bijective (asChar ∘ Φ) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hcomp, le_antisymm (Fintype.card_le_of_injective _ hcomp) (AddChar.card_addChar_le A ℂ)⟩
  intro χ
  obtain ⟨b, hb⟩ := hbij.surjective (asChar χ)
  have he : Φ b = χ := hcoe hb
  refine ⟨b, fun a => DFunLike.congr_fun he.symm a, ?_⟩
  intro c hc
  apply hinj
  rw [he]
  exact AddMonoidHom.ext fun a => (hc a).symm

open scoped Classical in
private theorem simultaneousSpaces {A W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (U : A → W ≃ₗ[ℂ] W)
    (hcomm : ∀ i j, U i * U j = U j * U i)
    (horder : ∀ i, ∃ k : ℕ, 0 < k ∧ U i ^ k = 1) :
    DirectSum.IsInternal (fun w : A → ℂ => ⨅ i,
      LinearMap.ker ((U i).toLinearMap - w i • (LinearMap.id : Module.End ℂ W))) := by
  let L : (W ≃ₗ[ℂ] W) →* Module.End ℂ W :=
    { toFun := fun e => e.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let F : A → Module.End ℂ W := fun i => L (U i)
  have hc (i j : A) : Commute (F i) (F j) := by
    change L (U i) * L (U j) = L (U j) * L (U i)
    rw [← map_mul, hcomm, map_mul]
  have hss (i : A) : (F i).IsSemisimple := by
    obtain ⟨k, hk, he⟩ := horder i
    have hp : (Polynomial.X ^ k - 1 : Polynomial ℂ).Separable :=
      Polynomial.X_pow_sub_one_separable_iff.mpr (Nat.cast_ne_zero.mpr hk.ne')
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero]
    change L (U i) ^ k = 1
    rw [← map_pow, he, map_one]
  have hm := fun i j => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i)
  have hi := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo F hm
  have ht := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo F hm
    (fun i => Module.End.iSup_maxGenEigenspace_eq_top (F i))
  have he (i : A) (z : ℂ) : (F i).maxGenEigenspace z =
      LinearMap.ker ((U i).toLinearMap - z • (LinearMap.id : Module.End ℂ W)) :=
    ((hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace z).trans
      Module.End.eigenspace_def
  simp_rw [he] at hi ht
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht

open scoped Classical in
private theorem finiteDecomposition {ι W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (E : ι → Submodule ℂ W) (hE : DirectSum.IsInternal E) :
    ∃ s : Finset ι, (∀ i, i ∈ s ↔ E i ≠ ⊥) ∧
      Module.finrank ℂ W = ∑ i ∈ s, Module.finrank ℂ (E i) ∧
      ∀ v : W, ∃! f : ι →₀ W, f.support ⊆ s ∧
        (∀ i ∈ s, f i ∈ E i) ∧ ∑ i ∈ s, f i = v := by
  have hi := hE.submodule_iSupIndep
  let _ : Fintype {i // E i ≠ ⊥} := hi.fintypeNeBotOfFiniteDimensional
  let s := {i | E i ≠ ⊥}.toFinset
  have hs (i : ι) : i ∈ s ↔ E i ≠ ⊥ := Set.mem_toFinset
  refine ⟨s, hs, ?_, ?_⟩
  · let G : {i // E i ≠ ⊥} → Submodule ℂ W := fun i => E i
    have hG : DirectSum.IsInternal G := DirectSum.isInternal_ne_bot_iff.mpr hE
    have hd := (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG).finrank_eq
    rw [Finset.sum_subtype s hs, ← hd, Module.finrank_directSum]
  · intro v
    have hv : v ∈ iSup E := by rw [hE.submodule_iSup_eq_top]; exact Submodule.mem_top
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp E v).mp hv
    have hsub : f.support ⊆ s := by
      intro i hi'
      apply (hs i).mpr
      intro hbot
      exact (Finsupp.mem_support_iff.mp hi') ((Submodule.mem_bot ℂ).mp (hbot ▸ hf i))
    have htotal : ∑ i ∈ s, f i = v := by
      rw [← Finset.sum_subset hsub (fun _ _ hn => Finsupp.notMem_support_iff.mp hn)]
      exact hsum
    refine ⟨f, ⟨hsub, fun i _ => hf i, htotal⟩, ?_⟩
    rintro g ⟨hg, hmem, htot⟩
    apply Finsupp.ext
    intro i
    by_cases his : i ∈ s
    · exact (iSupIndep_iff_finsetSum_eq_imp_eq E).mp hi s g f
        (fun j hj => ⟨hmem j hj, hf j⟩) (htot.trans htotal.symm) i his
    · exact (Finsupp.notMem_support_iff.mp (mt (@hg i) his)).trans
        (Finsupp.notMem_support_iff.mp (mt (@hsub i) his)).symm

private theorem translateSpaces {A W : Type} [AddCommGroup W] [Module ℂ W]
    (U T : A → W ≃ₗ[ℂ] W) (ρ : A → A → ℂ)
    (hne : ∀ a b, ρ a b ≠ 0)
    (hsep : ∀ b c, (∀ a, ρ a b = ρ a c) → b = c)
    (hUT : ∀ a b v, U a (T b v) = ρ a b • T b (U a v)) :
    let E := fun w : A → ℂ => ⨅ i,
      LinearMap.ker ((U i).toLinearMap - w i • (LinearMap.id : Module.End ℂ W))
    ∀ w : A → ℂ, E w ≠ ⊥ →
      Function.Injective (fun b a => ρ a b * w a) ∧
      ∀ b, Submodule.map (T b).toLinearMap (E w) = E (fun a => ρ a b * w a) := by
  intro E
  have mem (w : A → ℂ) (v : W) : v ∈ E w ↔ ∀ a, U a v = w a • v := by
    simp only [E, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    rfl
  intro w hw
  constructor
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
    have hn (a : A) : w a ≠ 0 := by
      intro ha
      have he := (mem w v).mp hv a
      rw [ha, zero_smul] at he
      exact hv0 ((U a).injective (he.trans (map_zero (U a)).symm))
    intro b c he
    exact hsep b c fun a => mul_right_cancel₀ (hn a) (congrFun he a)
  · intro b
    have hiff (v : W) : T b v ∈ E (fun a => ρ a b * w a) ↔ v ∈ E w := by
      rw [mem, mem]
      apply forall_congr'
      intro a
      rw [hUT, mul_smul, smul_right_inj (hne a b), ← map_smul, (T b).injective.eq_iff]
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact (hiff v).mpr hv
    · intro u hu
      obtain ⟨v, rfl⟩ := (T b).surjective u
      exact ⟨v, (hiff v).mp hu, rfl⟩

private theorem orbitDivides {A ι : Type} [AddCommGroup A] [Fintype A]
    (τ : ι → A → ι) (hzero : ∀ i, τ i 0 = i)
    (hadd : ∀ i b c, τ (τ i b) c = τ i (b + c))
    (d : ι → ℕ) (s : Finset ι)
    (hfree : ∀ i ∈ s, Function.Injective (τ i))
    (hstable : ∀ i ∈ s, ∀ b, τ i b ∈ s ∧ d (τ i b) = d i) :
    Fintype.card A ∣ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    let o := Finset.univ.image (τ i)
    have hsub : o ⊆ s := by
      intro j hj
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      exact (hstable i hi b).1
    have hne : o.Nonempty := ⟨τ i 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    rw [← Finset.sum_sdiff hsub]
    apply dvd_add
    · apply ih _ (Finset.sdiff_ssubset hsub hne)
      · exact fun j hj => hfree j (Finset.mem_sdiff.mp hj).1
      · intro j hj b
        obtain ⟨hjs, hjo⟩ := Finset.mem_sdiff.mp hj
        obtain ⟨hmem, hd⟩ := hstable j hjs b
        refine ⟨Finset.mem_sdiff.mpr ⟨hmem, ?_⟩, hd⟩
        intro he
        obtain ⟨c, _, hc⟩ := Finset.mem_image.mp he
        apply hjo
        refine Finset.mem_image.mpr ⟨c + -b, Finset.mem_univ _, ?_⟩
        rw [← hadd, hc, hadd, add_neg_cancel, hzero]
    · change Fintype.card A ∣ ∑ j ∈ Finset.univ.image (τ i), d j
      rw [Finset.sum_image (hfree i hi).injOn]
      simp only [fun b => (hstable i hi b).2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact dvd_mul_right _ _

theorem part3 : (by
  classical
  exact (∀ (R W:Type) [CommRing R] [Fintype R] [AddCommGroup W]
   [Module ℂ W] [FiniteDimensional ℂ W] (h:ℕ)
   (ψ:R →+ Additive ℂˣ),
   let A:=Fin h → R
   let dot:=fun a b:A => ∑ i,a i*b i
   let val:=fun t:R => ((Additive.toMul (ψ t):ℂˣ):ℂ)
   ∀ (U T:A → W ≃ₗ[ℂ] W),
   let eig:=fun wgt:A → ℂ => ⨅ a:A,
     LinearMap.ker ((U a).toLinearMap-wgt a • (LinearMap.id:Module.End ℂ W))
   (∀ a:R,a≠0 → ∃ b:R,ψ (a*b)≠0) →
   (∀ a b:A,(U a)*(U b)=(U b)*(U a)) →
   (∀ a:A,∃ k:ℕ,0<k ∧ (U a)^k=1) →
   (∀ a b:A,∀ v:W,U a (T b v)=val (dot a b) • T b (U a v)) →
   (∀ χ:A →+ Additive ℂˣ,∃! b:A,∀ a:A,χ a=ψ (dot a b)) ∧
   (∃ Λ:Finset (A → ℂ),
     (∀ wgt∈Λ,eig wgt≠⊥) ∧
     ∀ v:W,∃! f:(A → ℂ) →₀ W,f.support⊆Λ ∧
       (∀ wgt∈Λ,f wgt∈eig wgt) ∧ ∑ wgt∈Λ,f wgt=v) ∧
   (∀ wgt:A → ℂ,eig wgt≠⊥ →
     Function.Injective (fun b:A => fun a:A => val (dot a b)*wgt a) ∧
     ∀ b:A,Submodule.map (T b).toLinearMap (eig wgt)=
       eig (fun a:A => val (dot a b)*wgt a)) ∧
   Fintype.card A ∣ Module.finrank ℂ W ∧
   ∀ (q c d:ℕ) (coeff:ℂ),1<q → Fintype.card R=q^(2*c) → d=2*h →
   (Module.finrank ℂ W:ℂ)=coeff*(q^(c*d):ℕ) → coeff≠0 →
   q^(c*d)∣Module.finrank ℂ W ∧
   ∃ z:ℕ,0<z ∧ coeff=(z:ℂ))) := by
  classical
  intro R W _ _ _ _ _ h ψ A dot val U T eig hψ hcomm horder hUT
  obtain ⟨Λ, hΛ, hdim, hdec⟩ :=
    finiteDecomposition eig (simultaneousSpaces U hcomm horder)
  let ρ := fun a b : A => val (dot a b)
  have hne (a b : A) : ρ a b ≠ 0 := (Additive.toMul (ψ (dot a b))).ne_zero
  have hsep (b c : A) (he : ∀ a, ρ a b = ρ a c) : b = c := by
    apply separatesPoints h ψ hψ b c
    intro a
    exact Additive.toMul.injective (Units.ext (he a))
  have hact := translateSpaces U T ρ hne hsep hUT
  refine ⟨perfectPairing h ψ hψ, ⟨Λ, fun w hw => (hΛ w).mp hw, hdec⟩, hact, ?_⟩
  let τ := fun (w : A → ℂ) (b a : A) => ρ a b * w a
  have hzero (w : A → ℂ) : τ w 0 = w := by
    funext a
    simp [τ, ρ, dot, val, A]
  have hadd (w : A → ℂ) (b c : A) : τ (τ w b) c = τ w (b + c) := by
    funext a
    have hd : dot a (b + c) = dot a b + dot a c := by
      simp only [dot, A, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hr : ρ a (b + c) = ρ a b * ρ a c := by
      simp only [ρ, val, hd, map_add, toMul_add, Units.val_mul]
    change ρ a c * (ρ a b * w a) = ρ a (b + c) * w a
    rw [hr, mul_left_comm, mul_assoc]
  have hdiv : Fintype.card A ∣ Module.finrank ℂ W := by
    rw [hdim]
    apply orbitDivides τ hzero hadd (fun w => Module.finrank ℂ (eig w)) Λ
    · exact fun w hw => (hact w ((hΛ w).mp hw)).1
    · intro w hw b
      have hw' := (hΛ w).mp hw
      have hm : Submodule.map (T b).toLinearMap (eig w) = eig (τ w b) := (hact w hw').2 b
      rw [hΛ, ← hm]
      exact ⟨mt Submodule.map_eq_bot_iff.mp hw', (T b).finrank_map_eq (eig w)⟩
  refine ⟨hdiv, ?_⟩
  intro q c d coeff hq hR hd heq hn
  have hc : Fintype.card A = q ^ (c * d) := by
    change Fintype.card (Fin h → R) = _
    rw [Fintype.card_pi_const, hR, ← pow_mul, hd]
    ac_rfl
  rw [hc] at hdiv
  refine ⟨hdiv, ?_⟩
  obtain ⟨z, hz⟩ := hdiv
  have hq0 : ((q ^ (c * d) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hq)))
  have hcoeff : coeff = (z : ℂ) := by
    apply mul_right_cancel₀ hq0
    rw [← heq, hz, Nat.cast_mul, mul_comm]
  refine ⟨z, Nat.pos_of_ne_zero ?_, hcoeff⟩
  intro he
  exact hn (by rw [hcoeff, he, Nat.cast_zero])

end Conjectures.EdgePublic.HcHeisenbergDualityIntegralCoefficients
