import Mathlib

-- Reused from the verified Jordan flags proof by allezgavin (GPT-6.3-Astra, Codex).
namespace RayJFlag
open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem chain_inj (T : End F V) (m : ℕ) (hm : T ^ m = 0)
    (v : V) (l : V →ₗ[F] F) (hl : l ((T ^ (m-1)) v) = 1) :
    Function.Injective
      ((LinearMap.pi (fun i : Fin m => l.comp (T ^ i.val))).comp
        (Fintype.linearCombination F (fun i : Fin m => (T ^ i.val) v))) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have aux : ∀ j (hj : j < m), c ⟨j,hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      let k : Fin m := ⟨m - 1 - j, by omega⟩
      have e := congrFun hc k
      change l ((T ^ k.val) (Fintype.linearCombination F
        (fun i : Fin m => (T ^ i.val) v) c)) = 0 at e
      rw [Fintype.linearCombination_apply, map_sum, map_sum,
        Finset.sum_eq_single (⟨j,hj⟩ : Fin m)] at e
      · have hkj : k.val + j = m - 1 := by dsimp [k]; omega
        simpa only [map_smul, ← mul_apply_eq_comp, ← pow_add, hkj, hl, smul_eq_mul, mul_one] using e
      · intro i _ hij
        by_cases h : i.val < j
        · simp [show c i = 0 from ih i.val h i.isLt]
        · have hn : i.val ≠ j := fun he => hij (Fin.ext he)
          have hki : m ≤ k.val + i.val := by dsimp [k]; omega
          simp only [map_smul, ← mul_apply_eq_comp, ← pow_add, pow_eq_zero_of_le hki hm,
            LinearMap.zero_apply, map_zero, smul_zero]
      · simp
  exact funext fun i => aux i.val i.isLt

private theorem pair_bij {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (A : V →ₗ[F] U) (R : U →ₗ[F] V) (hi : Function.Injective (A.comp R)) :
    Function.Bijective (R.coprod A.ker.subtype) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨c,w⟩ hw
    change R c + w.val = 0 at hw
    have e := congrArg A hw
    rw [map_add, LinearMap.mem_ker.mp w.property, add_zero, map_zero] at e
    have h : c = 0 := hi (by rw [map_zero]; exact e)
    subst c
    rw [map_zero, zero_add] at hw
    exact Prod.ext rfl (Subtype.ext hw)
  · intro x
    obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective hi (A x)
    change A (R c) = A x at hc
    refine ⟨(c, ⟨x - R c, LinearMap.mem_ker.mpr (by rw [map_sub, hc, sub_self])⟩), ?_⟩
    change R c + (x - R c) = x
    abel


private theorem split_chain [Nontrivial V] (T : End F V) (hT : IsNilpotent T) :
    ∃ (m : ℕ) (v : V) (W : Submodule F V) (e : ((Fin m → F) × W) ≃ₗ[F] V),
      0 < m ∧ T ^ m = 0 ∧ W ≠ ⊤ ∧ (∀ x ∈ W, T x ∈ W) ∧
      (∀ i : Fin m, e (Pi.basisFun F (Fin m) i, 0) = (T ^ i.val) v) ∧
      (∀ w : W, e (0, w) = w.val) := by
  classical
  have ht : ∃ n : ℕ, T ^ n = 0 := hT
  let m := Nat.find ht
  have hm : T ^ m = 0 := Nat.find_spec ht
  have hp : 0 < m := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, pow_zero] at hm
    exact one_ne_zero hm
  have hn : T ^ (m-1) ≠ 0 := Nat.find_min ht (show m-1 < m by omega)
  obtain ⟨v,hv⟩ : ∃ v, (T ^ (m-1)) v ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F hv
  let A : V →ₗ[F] (Fin m → F) := LinearMap.pi (fun i : Fin m => l.comp (T ^ i.val))
  let R := Fintype.linearCombination F (fun i : Fin m => (T ^ i.val) v)
  let e := LinearEquiv.ofBijective _ (pair_bij A R (chain_inj T m hm v l hl))
  refine ⟨m,v,A.ker,e,hp,hm,?_,?_,?_,?_⟩
  · intro ht'
    have h : v ∈ A.ker := ht'.symm ▸ Submodule.mem_top
    have he := congrFun (LinearMap.mem_ker.mp h) (⟨m-1,by omega⟩ : Fin m)
    exact one_ne_zero (hl.symm.trans he)
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    change l ((T ^ i.val) (T x)) = 0
    rw [← mul_apply_eq_comp, ← pow_succ]
    by_cases hi : i.val + 1 < m
    · exact congrFun (LinearMap.mem_ker.mp hx) ⟨i.val+1,hi⟩
    · rw [pow_eq_zero_of_le (le_of_not_gt hi) hm, LinearMap.zero_apply, map_zero]
  · intro i
    change R (Pi.basisFun F (Fin m) i) + (0 : V) = _
    rw [add_zero, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
  · intro w
    change R 0 + w.val = _
    rw [map_zero, zero_add]

private def adjoinIdx {I : Type} (d : Option I → ℕ) :
    (Σ i : Option I, Fin (d i)) ≃ Fin (d none) ⊕ (Σ i : I, Fin (d (some i))) where
  toFun
    | ⟨none,k⟩ => .inl k
    | ⟨some i,k⟩ => .inr ⟨i,k⟩
  invFun
    | .inl k => ⟨none,k⟩
    | .inr ⟨i,k⟩ => ⟨some i,k⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | ⟨_,_⟩) <;> rfl


private def Chains (T : End F V) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (b : Basis (Σ i : I, Fin (d i)) F V),
    Finite I ∧ (∀ i, 0 < d i) ∧
    ∀ (i : I) (k : Fin (d i)), T (b ⟨i,k⟩) =
      if h : k.val + 1 < d i then b ⟨i,⟨k.val + 1,h⟩⟩ else 0

private theorem add_chain (T : End F V) (m : ℕ) (v : V) (W : Submodule F V)
    (e : ((Fin m → F) × W) ≃ₗ[F] V) (hp : 0 < m) (hm : T ^ m = 0)
    (hw : ∀ x ∈ W, T x ∈ W)
    (he : ∀ i : Fin m, e (Pi.basisFun F (Fin m) i, 0) = (T ^ i.val) v)
    (he' : ∀ w : W, e (0, w) = w.val)
    (ih : Chains (T.restrict hw)) : Chains T := by
  obtain ⟨I,d,b,hI,hd,hb⟩ := ih
  let D : Option I → ℕ := fun i => match i with | none => m | some j => d j
  let p := ((Pi.basisFun F (Fin m)).prod b).map e
  let B := p.reindex (adjoinIdx D).symm
  have hn : ∀ k : Fin m, B ⟨none,k⟩ = (T ^ k.val) v := by
    intro k
    erw [Basis.reindex_apply]
    change p (Sum.inl k) = _
    rw [Basis.map_apply, Basis.prod_apply]
    exact he k
  have hs : ∀ (i : I) (k : Fin (d i)), B ⟨some i,k⟩ = (b ⟨i,k⟩).val := by
    intro i k
    erw [Basis.reindex_apply]
    change p (Sum.inr ⟨i,k⟩) = _
    rw [Basis.map_apply, Basis.prod_apply]
    exact he' _
  refine ⟨Option I,D,B,inferInstance,?_,?_⟩
  · rintro (_ | i)
    · exact hp
    · exact hd i
  · rintro (_ | i) k
    · change Fin m at k
      rw [hn, ← mul_apply_eq_comp, ← pow_succ']
      split
      · rename_i h
        exact (hn ⟨k.val+1,h⟩).symm
      · rename_i h
        change ¬ k.val + 1 < m at h
        rw [pow_eq_zero_of_le (le_of_not_gt h) hm, LinearMap.zero_apply]
    · change Fin (d i) at k
      rw [hs]
      change ((T.restrict hw) (b ⟨i,k⟩)).val = _
      rw [hb]
      by_cases h : k.val + 1 < d i
      · rw [dite_eq_left h, dite_eq_left (show k.val + 1 < D (some i) from h)]
        exact (hs i _).symm
      · rw [dite_eq_right h, dite_eq_right (show ¬ k.val + 1 < D (some i) from h)]
        rfl

private theorem all_chains [FiniteDimensional F V] (n : ℕ) (T : End F V)
    (ht : IsNilpotent T) (hn : finrank F V ≤ n) : Chains T := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    refine ⟨Empty, fun _ => 1, Basis.empty V, inferInstance, ?_, ?_⟩ <;> intro i <;> cases i
  | succ n ih =>
    cases subsingleton_or_nontrivial V with
    | inl h =>
      exact ih T ht (by rw [finrank_zero_iff.mpr h]; exact Nat.zero_le _)
    | inr h =>
      obtain ⟨m,v,W,e,hp,hm,hw,hi,he,he'⟩ := split_chain T ht
      apply add_chain T m v W e hp hm hi he he'
      apply ih
      · refine ⟨m, ?_⟩
        rw [End.pow_restrict]
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        change (T ^ m) w.val = 0
        rw [hm, LinearMap.zero_apply]
      · have hlt := Submodule.finrank_lt hw
        omega


theorem jordan : ∀ (F:Type*) [Field F] (a:ℕ) (E:Matrix (Fin a) (Fin a) F), E^a=0 →
 ∃ (r:ℕ) (len:Fin r → ℕ) (e:(Σ c:Fin r,Fin (len c)) ≃ Fin a)
   (b:Module.Basis (Fin a) F (Fin a → F)),
 (∀ c, 0<len c) ∧ (∑ c,len c)=a ∧
 (∀ (c:Fin r) (k:Fin (len c)), E.mulVec (b (e ⟨c,k⟩))=
   if h:k.val+1<len c then b (e ⟨c,⟨k.val+1,h⟩⟩) else 0) := by

  classical
  intro F inst a E hE
  have ht : IsNilpotent (Matrix.toLin' E) :=
    ⟨a, by rw [← Matrix.toLin'_pow, hE, map_zero]⟩
  obtain ⟨I,d,b,hI,hd,hb⟩ := all_chains _ (Matrix.toLin' E) ht le_rfl
  let _ := Fintype.ofFinite I
  let r := Fintype.card I
  let f : Fin r ≃ I := (Fintype.equivFin I).symm
  let len : Fin r → ℕ := fun i => d (f i)
  let u : (Σ c : Fin r, Fin (len c)) ≃ (Σ i : I, Fin (d i)) :=
    Equiv.sigmaCongrLeft (β := fun i => Fin (d i)) f
  have hc : Fintype.card (Σ i : I, Fin (d i)) = a := by
    rw [← finrank_eq_card_basis b]
    simp
  let g := Fintype.equivFinOfCardEq hc
  refine ⟨r,len,u.trans g,b.reindex g,fun i => hd (f i),?_,?_⟩
  · simpa only [Fintype.card_sigma, Fintype.card_fin] using
      (Fintype.card_congr u).trans hc
  · intro c k
    have hv : ∀ j : Fin (len c), (b.reindex g) ((u.trans g) ⟨c,j⟩) = b ⟨f c,j⟩ := by
      intro j
      rw [Basis.reindex_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    rw [hv, ← Matrix.toLin'_apply, hb]
    by_cases h : k.val + 1 < len c
    · rw [dite_eq_left (show k.val + 1 < d (f c) from h), dite_eq_left h, hv]
    · rw [dite_eq_right (show ¬ k.val + 1 < d (f c) from h), dite_eq_right h]

end RayJFlag
