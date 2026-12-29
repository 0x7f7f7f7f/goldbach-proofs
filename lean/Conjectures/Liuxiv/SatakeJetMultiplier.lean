import Mathlib

namespace SJ
noncomputable section
open scoped Classical

variable {X : Type} [CommGroup X]

def delta (t : X →* ℂˣ) (x : X) : MonoidAlgebra ℂ X :=
  MonoidAlgebra.of ℂ X x - algebraMap ℂ (MonoidAlgebra ℂ X) (t x : ℂ)

def ideal (S : Finset X) (t : X →* ℂˣ) : Ideal (MonoidAlgebra ℂ X) :=
  Ideal.span (delta t '' (S : Set X))

def small (S : Finset X) (k : ℕ) (f : MonoidAlgebra ℂ X) : Prop :=
    ∀ x, f.coeff x ≠ 0 → ∃ (n : ℕ) (u : Fin n → X), n < k ∧
        (∀ i, u i ∈ S) ∧ x = ∏ i, u i

def rep (S : Finset X) (k : ℕ) (J : Ideal (MonoidAlgebra ℂ X)) : Prop :=
  ∀ f : MonoidAlgebra ℂ X, ∃ g, small S k g ∧ f-g ∈ J

def aug (t : X →* ℂˣ) (f : MonoidAlgebra ℂ X) :=
  algebraMap ℂ (MonoidAlgebra ℂ X) (MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp t) f)

end
end SJ

namespace SJ

variable {X : Type} [CommGroup X] (S : Finset X)
    (hS : ∀ x : X, ∃ (n : ℕ) (u : Fin n → X), (∀ i, u i ∈ S) ∧ x = ∏ i, u i)

include hS

theorem aug_mem (t : X →* ℂˣ) (f : MonoidAlgebra ℂ X) : f - aug t f ∈ ideal S t := by
  rw [← Ideal.Quotient.eq]
  unfold aug
  induction f using MonoidAlgebra.induction_on with
  | of x =>
    obtain ⟨n, u, hu, rfl⟩ := hS x
    rw [MonoidAlgebra.lift_of]
    simp only [map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨u i, hu i, rfl⟩)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul c x hx =>
    rw [Algebra.smul_def, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, map_mul, map_mul, hx]

theorem coprime {s t : X →* ℂˣ} (h : s ≠ t) : IsCoprime (ideal S s) (ideal S t) := by
  classical
  have hx : ∃ x, (t x : ℂ) ≠ (s x : ℂ) := by
    by_contra! hn
    exact h (MonoidHom.ext fun x => Units.ext (hn x).symm)
  obtain ⟨x, hx⟩ := hx
  let J := ideal S s ⊔ ideal S t
  have hs : MonoidAlgebra.of ℂ X x - algebraMap ℂ (MonoidAlgebra ℂ X) (s x : ℂ) ∈ J := by
    have hm := aug_mem S hS s (MonoidAlgebra.of ℂ X x)
    rw [aug, MonoidAlgebra.lift_of] at hm
    exact (show ideal S s ≤ J from le_sup_left) hm
  have ht : MonoidAlgebra.of ℂ X x - algebraMap ℂ (MonoidAlgebra ℂ X) (t x : ℂ) ∈ J := by
    have hm := aug_mem S hS t (MonoidAlgebra.of ℂ X x)
    rw [aug, MonoidAlgebra.lift_of] at hm
    exact (show ideal S t ≤ J from le_sup_right) hm
  have hJ := J.sub_mem hs ht
  rw [sub_sub_sub_cancel_left, ← map_sub] at hJ
  have hu := J.mul_mem_left (algebraMap ℂ (MonoidAlgebra ℂ X) ((t x : ℂ) - (s x : ℂ))⁻¹) hJ
  rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hx), map_one] at hu
  exact Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.eq_top_iff_one J).mpr hu)

end SJ

namespace SJ
open Finset
open scoped Classical

lemma small_delta {X : Type} [CommGroup X] {S : Finset X} {k : ℕ} {g : MonoidAlgebra ℂ X}
    (t : X →* ℂˣ) {x : X} (hx : x ∈ S) (hg : small S k g) :
    small S (k+1) (delta t x * g) := by
  intro y hy
  by_cases e : g.coeff y = 0
  · have h : g.coeff (x⁻¹ * y) ≠ 0 := by
      intro hv
      apply hy
      rw [delta,sub_mul,← Algebra.smul_def,MonoidAlgebra.coeff_sub,Finsupp.sub_apply,
        MonoidAlgebra.coeff_smul_apply,e,smul_zero,sub_zero]
      change (MonoidAlgebra.single x (1 : ℂ) * g).coeff y = _
      rw [MonoidAlgebra.coeff_single_mul_apply,hv,mul_zero]
    obtain ⟨n,u,hn,hs,hu⟩ := hg _ h
    refine ⟨n+1,Fin.cons x u,by omega,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · simpa using hx
      · simpa using hs _
    · simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,←hu,mul_inv_cancel_left]
  · obtain ⟨n,u,hn,hs,hu⟩ := hg _ e
    exact ⟨n,u,by omega,hs,hu⟩

end SJ

namespace SJ
noncomputable section
open scoped Classical

theorem step {X : Type} [CommGroup X] (S : Finset X) (t : X →* ℂˣ) (k : ℕ)
    (J : Ideal (MonoidAlgebra ℂ X)) (ha : ∀ f, f - aug t f ∈ ideal S t) (h : rep S k J) :
    rep S (k+1) (ideal S t * J) := by
  have addSmall {a b : MonoidAlgebra ℂ X} (h₁ : small S (k+1) a) (h₂ : small S (k+1) b) :
      small S (k+1) (a+b) := by
    intro x hx
    by_cases h' : a.coeff x = 0
    · exact h₂ x (by simpa [MonoidAlgebra.coeff_add,h'] using hx)
    · exact h₁ x h'
  intro f
  have hm : f - aug t f ∈ Submodule.span (MonoidAlgebra ℂ X)
      (delta t '' (S : Set X)) := ha f
  have p : ∀ a : MonoidAlgebra ℂ X, ∃ g, small S (k+1) g ∧
      a*(f-aug t f)-g ∈ ideal S t * J := by
    refine Submodule.span_induction (p := fun b _ => ∀ a : MonoidAlgebra ℂ X,
      ∃ g, small S (k+1) g ∧ a*b-g ∈ ideal S t * J) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨x,hx,rfl⟩ a
      obtain ⟨g,hg,hg'⟩ := h a
      have hx' : delta t x ∈ ideal S t := Ideal.subset_span ⟨x,hx,rfl⟩
      refine ⟨delta t x * g, small_delta t hx hg, ?_⟩
      rw [mul_comm a, ←mul_sub]
      exact Ideal.mul_mem_mul hx' hg'
    · intro a
      exact ⟨0, by simp [small], by simp⟩
    · intro b c _ _ hb hc a
      obtain ⟨g,hg,hg'⟩ := hb a
      obtain ⟨j,hj,hj'⟩ := hc a
      refine ⟨g+j,addSmall hg hj,?_⟩
      rw [mul_add, add_sub_add_comm]
      exact (ideal S t * J).add_mem hg' hj'
    · intro b c _ hc a
      rw [smul_eq_mul, ←mul_assoc]
      exact hc (a*b)
  obtain ⟨g,hg,hg'⟩ := p 1
  have hc : small S (k+1) (aug t f) := by
    intro x hx
    have hx1 : x = 1 := by
      by_contra hn
      simp [aug, MonoidAlgebra.coe_algebraMap, Finsupp.single_apply, Ne.symm hn, hn] at hx
    exact ⟨0,Fin.elim0,Nat.zero_lt_succ k,fun i => Fin.elim0 i,by simpa using hx1⟩
  refine ⟨aug t f + g,addSmall hc hg,?_⟩
  rw [←sub_sub]
  simpa only [one_mul] using hg'

end
end SJ

namespace SJ
open Finset
noncomputable section
open scoped Classical

variable {X : Type} [CommGroup X]

lemma evaluate {S : Finset X} {d : ℕ} {t : X →* ℂˣ} (A : Type)
    [CommRing A] [Algebra ℂ A] (I : Ideal A) (hi : I ^ d = ⊥) (χ : X →* Aˣ)
    (hc : ∀ x ∈ S, (χ x : A) - algebraMap ℂ A (t x : ℂ) ∈ I)
    {P Q : MonoidAlgebra ℂ X} (h : P - Q ∈ (ideal S t)^d) :
    P.coeff.sum (fun x c => algebraMap ℂ A c * (χ x : A)) =
      Q.coeff.sum (fun x c => algebraMap ℂ A c * (χ x : A)) := by
  let e := MonoidAlgebra.lift ℂ A X ((Units.coeHom A).comp χ)
  have he : Ideal.map e (ideal S t) ≤ I := by
    rw [Ideal.map_le_iff_le_comap,ideal,Ideal.span_le]
    rintro _ ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe,Ideal.mem_comap,delta,map_sub,AlgHom.commutes]
    dsimp only [e]
    rw [MonoidAlgebra.lift_of]
    exact hc x hx
  have h1 : Ideal.map e ((ideal S t)^d) ≤ ⊥ := by
    rw [Ideal.map_pow,←hi]
    exact Ideal.pow_right_mono he d
  have h2 := Ideal.mem_bot.mp (h1 (Ideal.mem_map_of_mem e h))
  rw [map_sub,sub_eq_zero] at h2
  exact h2

lemma raw (S : Finset X) (Ω : Finset (X →* ℂˣ)) (d : ℕ)
    (grow : ∀ t : X →* ℂˣ, ∀ k J, rep S k J → rep S (k+1) (ideal S t * J))
    (hc : ∀ {s t : X →* ℂˣ}, s ≠ t → IsCoprime (ideal S s) (ideal S t))
    (f : (X →* ℂˣ) → X →₀ ℂ) :
    ∃ P : X →₀ ℂ,
      (∀ x, P x ≠ 0 → ∃ (n : ℕ) (u : Fin n → X), n < d * Ω.card ∧
        (∀ i, u i ∈ S) ∧ x = ∏ i, u i) ∧
      ∀ (t : X →* ℂˣ), t ∈ Ω →
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (I : Ideal A), I ^ d = ⊥ →
      ∀ χ : X →* Aˣ, (∀ x ∈ S, (χ x : A) - algebraMap ℂ A (t x : ℂ) ∈ I) →
        P.sum (fun x c => algebraMap ℂ A c * (χ x : A)) =
          (f t).sum (fun x c => algebraMap ℂ A c * (χ x : A)) := by
  let K (t : X →* ℂˣ) := (ideal S t)^d
  have stepD (t : X →* ℂˣ) (k : ℕ) (J : Ideal (MonoidAlgebra ℂ X)) (hr : rep S k J) (j : ℕ) :
      rep S (k+j) ((ideal S t)^j * J) := by
    induction j with
    | zero => simpa using hr
    | succ j ih =>
      rw [pow_succ',mul_assoc,←Nat.add_assoc]
      exact grow t _ _ ih
  have hrep (T : Finset (X →* ℂˣ)) : rep S (d * T.card) (∏ t ∈ T, K t) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [prod_empty,Ideal.one_eq_top]
      refine fun f => ⟨0,?_,Submodule.mem_top⟩
      simp [small]
    | @insert t T ht ih =>
      rw [prod_insert ht,card_insert_of_notMem ht,mul_add,mul_one]
      exact stepD t _ _ ih d
  have hpair : Pairwise (Function.onFun IsCoprime (fun t : Ω => K t.val)) :=
    fun _ _ he => (hc (fun eq => he (Subtype.ext eq))).pow
  let F (t : X →* ℂˣ) : MonoidAlgebra ℂ X := ⟨f t⟩
  obtain ⟨Q,hQ⟩ := Ideal.exists_forall_sub_mem_ideal hpair (fun t : Ω => F t.val)
  obtain ⟨P,hP,hd⟩ := hrep Ω Q
  refine ⟨P.coeff,hP,fun t ht A _ _ I hi χ hχ => ?_⟩
  apply evaluate (P := P) (Q := F t) A I hi χ hχ
  have hle : (∏ t ∈ Ω, K t) ≤ K t := Ideal.prod_le_inf.trans (inf_le ht)
  have h1 := (K t).sub_mem (hQ ⟨t,ht⟩) (hle hd)
  convert h1 using 1
  abel

end
end SJ

namespace SJ

open Finset

variable {X W : Type} [CommGroup X] [Group W] [MulDistribMulAction W X]

lemma tr_eval {A : Type} [CommRing A] [Algebra ℂ A] (χ : X →* Aˣ)
    (w : W) (P : X →₀ ℂ) :
    Finsupp.linearCombination ℂ (fun x => (χ x : A))
        (Finsupp.domCongr (MulAction.toPerm w) P) =
      Finsupp.linearCombination ℂ (fun x => (χ (w • x) : A)) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x c =>
    rw [← Finsupp.domLCongr_apply (R := ℂ), Finsupp.domLCongr_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    rfl

lemma tr_val (w : W) (P : X →₀ ℂ) (x : X) :
    (Finsupp.domCongr (MulAction.toPerm w) P) x = P (w⁻¹ • x) := rfl

lemma tr_sum_val [Fintype W] (P : X →₀ ℂ) (x : X) :
    (∑ w : W, Finsupp.domCongr (MulAction.toPerm w) P) x =
      ∑ w : W, P (w⁻¹ • x) := by
  exact map_sum (Finsupp.applyAddHom x)
    (fun w : W => Finsupp.domCongr (MulAction.toPerm w) P) univ

theorem average (X W : Type) [CommGroup X] [Group W] [Finite W] [MulDistribMulAction W X]
    (S : Finset X) (Ω : Finset (X →* ℂˣ)) (d : ℕ)
    (_hd : 0 < d) (hs : ∀ w : W, ∀ x ∈ S, w • x ∈ S)
    (_hg : ∀ x : X, ∃ (n : ℕ) (u : Fin n → X), (∀ i, u i ∈ S) ∧ x = ∏ i, u i)
    (ho : ∀ w : W, ∀ t ∈ Ω, ∃ s ∈ Ω, ∀ x, s x = t (w • x))
    (f : (X →* ℂˣ) → X →₀ ℂ)
    (hf : ∀ w : W, ∀ s ∈ Ω, ∀ t ∈ Ω, (∀ x, t x = s (w • x)) →
      ∀ x, f t x = f s (w • x))
    (hp : ∃ P : X →₀ ℂ,
      (∀ x, P x ≠ 0 → ∃ (n : ℕ) (u : Fin n → X), n < d * Ω.card ∧
        (∀ i, u i ∈ S) ∧ x = ∏ i, u i) ∧
      ∀ (t : X →* ℂˣ), t ∈ Ω →
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (I : Ideal A), I ^ d = ⊥ →
      ∀ χ : X →* Aˣ, (∀ x ∈ S, (χ x : A) - algebraMap ℂ A (t x : ℂ) ∈ I) →
        P.sum (fun x c => algebraMap ℂ A c * (χ x : A)) =
          (f t).sum (fun x c => algebraMap ℂ A c * (χ x : A))) :
    ∃ P : X →₀ ℂ, (∀ w : W, ∀ x, P (w • x) = P x) ∧
      (∀ x, P x ≠ 0 → ∃ (n : ℕ) (u : Fin n → X), n < d * Ω.card ∧
        (∀ i, u i ∈ S) ∧ x = ∏ i, u i) ∧
      ∀ (t : X →* ℂˣ), t ∈ Ω →
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (I : Ideal A), I ^ d = ⊥ →
      ∀ χ : X →* Aˣ, (∀ x ∈ S, (χ x : A) - algebraMap ℂ A (t x : ℂ) ∈ I) →
        P.sum (fun x c => algebraMap ℂ A c * (χ x : A)) =
          (f t).sum (fun x c => algebraMap ℂ A c * (χ x : A)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨P, hP, he⟩ := hp
  refine ⟨(Fintype.card W : ℂ)⁻¹ • ∑ w : W, Finsupp.domCongr (MulAction.toPerm w) P, ?_, ?_, ?_⟩
  · intro b x
    rw [Finsupp.smul_apply, Finsupp.smul_apply, tr_sum_val, tr_sum_val]
    congr 1
    symm
    refine Fintype.sum_bijective _ (Group.mulLeft_bijective b) _ _ ?_
    intro w
    simp [mul_inv_rev, mul_smul]
  · intro x hx
    rw [Finsupp.smul_apply, tr_sum_val] at hx
    obtain ⟨w, hw⟩ : ∃ w : W, P (w⁻¹ • x) ≠ 0 := by
      by_contra! h
      exact hx (by simp [h])
    obtain ⟨n, u, hn, hu, hprod⟩ := hP _ hw
    refine ⟨n, fun i => w • u i, hn, fun i => hs w _ (hu i), ?_⟩
    have hh := congrArg (MulDistribMulAction.toMulEquiv X w) hprod
    rw [map_prod] at hh
    change w • w⁻¹ • x = _ at hh
    rw [smul_inv_smul] at hh
    exact hh
  · intro t ht A _ _ I hI χ hχ
    have hw (w : W) :
        Finsupp.linearCombination ℂ (fun x => (χ x : A))
          (Finsupp.domCongr (MulAction.toPerm w) P) =
        Finsupp.linearCombination ℂ (fun x => (χ x : A)) (f t) := by
      obtain ⟨s, hs', hst⟩ := ho w t ht
      have ht' : Finsupp.domCongr (MulAction.toPerm w) (f s) = f t := by
        ext x
        rw [tr_val, hf w t ht s hs' hst, smul_inv_smul]
      have h' := he s hs' A I hI (χ.comp (MulDistribMulAction.toMulEquiv X w).toMonoidHom)
        (fun x hx => by rw [hst]; exact hχ _ (hs w _ hx))
      calc
        _ = Finsupp.linearCombination ℂ (fun x => (χ (w • x) : A)) P := tr_eval _ _ _
        _ = Finsupp.linearCombination ℂ (fun x => (χ (w • x) : A)) (f s) := by
          simp only [Finsupp.linearCombination_apply, Algebra.smul_def]
          exact h'
        _ = _ := by rw [← tr_eval, ht']
    rw [← show ∀ R : X →₀ ℂ, Finsupp.linearCombination ℂ (fun x => (χ x : A)) R =
          R.sum (fun x c => algebraMap ℂ A c * (χ x : A)) from
            fun R => by simp only [Finsupp.linearCombination_apply, Algebra.smul_def]]
    rw [map_smul, map_sum]
    simp only [hw, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card W : ℂ) ≠ 0),
      one_smul]
    simp only [Finsupp.linearCombination_apply, Algebra.smul_def]

end SJ

theorem Conjectures.Liuxiv.SatakeJetMultiplier : (∀ (X W : Type) [CommGroup X] [Group W] [Finite W] [MulDistribMulAction W X]
      (S : Finset X) (Ω : Finset (X →* ℂˣ)) (d : ℕ),
    0 < d → (∀ w : W, ∀ x ∈ S, w • x ∈ S) →
    (∀ x : X, ∃ (n : ℕ) (u : Fin n → X), (∀ i, u i ∈ S) ∧ x = ∏ i, u i) →
    (∀ w : W, ∀ t ∈ Ω, ∃ s ∈ Ω, ∀ x, s x = t (w • x)) →
    ∀ f : (X →* ℂˣ) → X →₀ ℂ,
    (∀ w : W, ∀ s ∈ Ω, ∀ t ∈ Ω, (∀ x, t x = s (w • x)) →
      ∀ x, f t x = f s (w • x)) →
    ∃ P : X →₀ ℂ, (∀ w : W, ∀ x, P (w • x) = P x) ∧
      (∀ x, P x ≠ 0 → ∃ (n : ℕ) (u : Fin n → X), n < d * Ω.card ∧
        (∀ i, u i ∈ S) ∧ x = ∏ i, u i) ∧
      ∀ (t : X →* ℂˣ), t ∈ Ω →
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (I : Ideal A), I ^ d = ⊥ →
      ∀ χ : X →* Aˣ, (∀ x ∈ S, (χ x : A) - algebraMap ℂ A (t x : ℂ) ∈ I) →
        P.sum (fun x c => algebraMap ℂ A c * (χ x : A)) =
          (f t).sum (fun x c => algebraMap ℂ A c * (χ x : A))) := by
  classical
  intro X W _ _ _ _ S Ω d hd hs hg ho f hf
  exact SJ.average X W S Ω d hd hs hg ho f hf
    (SJ.raw S Ω d (fun t k J => SJ.step S t k J (SJ.aug_mem S hg t)) (SJ.coprime S hg) f)
