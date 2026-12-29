import Mathlib

namespace CollisionTaylor

variable {K L : Type} [Field K] [Field L] {m l : ℕ}

/-- Normalize by a coefficient of largest value among the given finite family. -/
lemma normalize (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    (c : Fin m → K) (bad : ∃ j, c j ∉ V) :
    ∃ j, c j ∉ V ∧ ∀ i, c i / c j ∈ V := by
  suffices h : ∀ s : Finset (Fin m), ∃ j, c j ∉ V ∧ ∀ i ∈ s, c i / c j ∈ V by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using bad
  | @insert i s _ ih =>
    obtain ⟨j,hj,hm⟩ := ih
    have hn : c j ≠ 0 := fun eq => hj (eq ▸ V.zero_mem)
    rcases hV (c i / c j) with hi | hi
    · exact ⟨j,hj,(Finset.forall_mem_insert _ _ _).mpr ⟨hi,hm⟩⟩
    · rw [inv_div] at hi
      by_cases hz : c i = 0
      · exact ⟨j,hj,(Finset.forall_mem_insert _ _ _).mpr ⟨by simp [hz],hm⟩⟩
      have hi' : c i ∉ V := by
        intro h
        exact hj (by simpa only [div_mul_cancel₀ _ hz] using V.mul_mem hi h)
      refine ⟨i,hi',(Finset.forall_mem_insert _ _ _).mpr ⟨by simp [hz],?_⟩⟩
      intro t ht
      simpa only [div_mul_div_cancel₀ hn] using V.mul_mem (hm t ht) hi

lemma coefficients (V : Subring K) (hV : ∀ x : K, x ∈ V ∨ x⁻¹ ∈ V)
    (inc : K →+* L) (S : Subring L) (back : ∀ x, inc x ∈ S ↔ x ∈ V)
    (c : Fin m → K) (w : Fin m → Fin l → L)
    (mem : ∀ a, (∑ b, inc (c b) * w b a) ∈ S)
    (test : ∀ x : Fin m → K, (∀ b, x b ∈ V) → (∃ b, x b ≠ 0 ∧ x b ∈ V ∧ (x b)⁻¹ ∈ V) →
      ∃ a, (∑ b, inc (x b) * w b a) ≠ 0 ∧ (∑ b, inc (x b) * w b a) ∈ S ∧
        (∑ b, inc (x b) * w b a)⁻¹ ∈ S) : ∀ i, c i ∈ V := by
  by_contra! bad
  obtain ⟨j,hj,hmax⟩ := normalize V hV c bad
  have hn : c j ≠ 0 := fun eq => hj (eq ▸ V.zero_mem)
  let x := fun i => c i / c j
  obtain ⟨a,ne,_,hinv⟩ := test x hmax ⟨j,by simp [x, hn]⟩
  have eq : inc (c j) * (∑ b, inc (x b) * w b a) = ∑ b, inc (c b) * w b a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← mul_assoc,← map_mul]; simp only [x,mul_div_cancel₀ _ hn]
  apply hj
  apply (back _).mp
  have h := S.mul_mem (mem a) hinv
  rw [← eq,mul_assoc,mul_inv_cancel₀ ne,mul_one] at h
  exact h

lemma integral {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsDomain A]
    [Algebra A K] [IsFractionRing A K] (h : A)
    (hyp : ∀ V : Subring K, (∀ x : K, x ∈ V ∨ x⁻¹ ∈ V) →
      (∀ r : R, algebraMap A K (algebraMap R A r) ∈ V) → algebraMap A K h ∈ V) :
    ∃ p : Polynomial R, p.Monic ∧ Polynomial.eval₂ (algebraMap R A) h p = 0 := by
  let f := (algebraMap A K).comp (algebraMap R A)
  let _ : Algebra R K := f.toAlgebra
  have hi : algebraMap A K h ∈ (integralClosure R K).toSubring := by
    by_contra bad
    obtain ⟨V,hV,hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn bad
    exact hx (hyp V.toSubring V.mem_or_inv_mem (fun r => hV ((integralClosure R K).algebraMap_mem r)))
  obtain ⟨p,hp,he⟩ := (mem_integralClosure_iff R K).mp hi
  refine ⟨p,hp,IsFractionRing.injective A K ?_⟩
  rw [Polynomial.hom_eval₂,map_zero]
  exact he

end CollisionTaylor

theorem Conjectures.LanglandsBridges.CollisionOperTaylorIntegrality : (by
  classical
  exact
    ∀ (R I Γ W Δ J : Type*) [CommRing R] [Fintype I] [Group Γ]
      [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : Γ →* Module.End ℂ W) (orbit : Δ → J → J)
      (A F G : I → Type) [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
      [∀ i, Algebra R (A i)] [∀ i, Field (F i)] [∀ i, Field (G i)]
      [∀ i, Algebra (A i) (F i)] [∀ i, IsFractionRing (A i) (F i)]
      (inc : ∀ i, F i →+* G i) (h : ∀ i, A i),
      let unit := fun {K : Type} [Field K] (V : Subring K) (x : K) =>
        x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V
      let bad := ∃ (U : Submodule ℂ W) (f : W →ₗ[ℂ] ℂ),
        (∀ g x, (x ∈ U → ρ g x ∈ U ∧ f (ρ g x) = f x)) ∧
        (∃ x, x ∈ U ∧ f x ≠ 0)
      (∃ (s : Finset Γ) (b : Γ → ℂ),
        s.card ≤ (Module.finrank ℂ W) ^ 2 + 1 ∧
        (∑ g ∈ s, b g) = 1 ∧ (∑ g ∈ s, b g • ρ g) = 0) →
      (∀ i (V : Subring (F i)),
        ((∀ x : F i, x ∈ V ∨ x⁻¹ ∈ V) →
         (∀ r : R, algebraMap (A i) (F i) (algebraMap R (A i) r) ∈ V) →
         ∃ (S : Subring (G i)) (δ : G i → G i) (u : J → G i)
           (data : Set (G i)) (m l : ℕ) (c : Fin m → F i)
           (w : Fin m → Fin l → G i) (P : MvPolynomial (Fin m) ↥V),
           MvPolynomial.eval₂ V.subtype c P = algebraMap (A i) (F i) (h i) ∧
           (∀ x, (inc i x ∈ S ↔ x ∈ V)) ∧
           (∀ x, (x ∈ S → δ x ∈ S)) ∧ data ⊆ S ∧
           (∀ j, u j ∈ S) ∧
           (∀ j a, (unit S (u (orbit a j)) → unit S (u j))) ∧
           (∀ j, ((∀ a, ¬ unit S (u (orbit a j))) → bad)) ∧
           (∀ T : Subring (G i),
             (data ⊆ T → (∀ j, u j ∈ T ∧ (u j)⁻¹ ∈ T) →
               (∀ x, (x ∈ T → δ x ∈ T)) →
               ∀ a, (∑ b, inc i (c b) * w b a) ∈ T)) ∧
           (∀ x : Fin m → F i, ((∀ b, x b ∈ V) → (∃ b, unit V (x b)) →
             ∃ a, unit S (∑ b, inc i (x b) * w b a))))) →
      ∃ p : Polynomial R, p.Monic ∧
        (∀ i, Polynomial.eval₂ (algebraMap R (A i)) (h i) p = 0) ∧
        (∀ i (z : A i →+* ℂ),
          Polynomial.eval₂ (z.comp (algebraMap R (A i))) (z (h i)) p = 0)) := by
  classical
  intro R I Γ W Δ J _ _ _ _ _ _ ρ orbit A F G _ _ _ _ _ _ _ inc h unit bad avg test
  obtain ⟨s,b,_,hs,hρ⟩ := avg
  have good : ¬ bad := by
    rintro ⟨U,f,inv,x,hx,ne⟩
    have eq := congrArg (fun T : Module.End ℂ W => f (T x)) hρ
    simp only [LinearMap.sum_apply,LinearMap.zero_apply,map_zero,map_sum,
      LinearMap.smul_apply,map_smul,smul_eq_mul] at eq
    have hz : (∑ g ∈ s, b g * f x) = 0 := by
      rw [← eq]
      exact Finset.sum_congr rfl fun g _ => by rw [(inv g x hx).2]
    rw [← Finset.sum_mul,hs,one_mul] at hz
    exact ne hz
  have per (i : I) : ∃ p : Polynomial R,
      p.Monic ∧ Polynomial.eval₂ (algebraMap R (A i)) (h i) p = 0 := by
    apply CollisionTaylor.integral (K := F i)
    intro V hV hR
    obtain ⟨S,δ,u,data,m,l,c,w,P,eval,back,hδ,hd,_,transfer,obstruct,mem,det⟩ := test i V hV hR
    have hu (j : J) : unit S (u j) := by
      by_contra hn
      exact good (obstruct j (fun a h' => hn (transfer j a h')))
    have hw := mem S hd (fun j => ⟨(hu j).2.1,(hu j).2.2⟩) hδ
    have hc := CollisionTaylor.coefficients V hV (inc i) S back c w hw det
    let v := fun j => (⟨c j,hc j⟩ : V)
    have he := MvPolynomial.eval₂_comp V.subtype v P
    rw [←eval]
    exact he ▸ (MvPolynomial.eval v P).property
  choose p hp he using per
  let P := ∏ i, p i
  have hv (i : I) : Polynomial.eval₂ (algebraMap R (A i)) (h i) P = 0 := by
    change Polynomial.eval₂RingHom (algebraMap R (A i)) (h i) (∏ j, p j) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (he i)
  refine ⟨P,Polynomial.monic_prod_of_monic _ _ (fun i _ => hp i),hv,?_⟩
  intro i z
  rw [← Polynomial.hom_eval₂,hv,map_zero]
