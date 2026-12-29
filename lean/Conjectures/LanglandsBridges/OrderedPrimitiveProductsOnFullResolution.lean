import Mathlib

/- Choose dual tests on the primitive classes. Expand the ordered products,
   retaining the original order of all factors. A term missing a leg is killed
   by that leg's contraction. In a term using all legs each occurs exactly
   once. The removal lemma tracks the sign and the remaining subword without
   assuming commutativity. Strict increase then leaves one diagonal term. -/

namespace OrderedResolution
open Finset
variable {E B C : Type} [Field E] [AddCommGroup B] [Module E B]
  [Ring C] [Algebra E C] {I J : Type} [Fintype J] [DecidableEq J]

lemma testing (u : J → Module.Dual E B) (hu : LinearIndependent E u) :
    ∃ b : J → B, ∀ i j, u i (b j) = if i = j then 1 else 0 := by
  let P := LinearMap.pi u
  have hp : Function.Surjective P := by
    rw [← LinearMap.dualMap_injective_iff,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro l h
    let e : J → J → E := fun j : J => Pi.single j (1 : E)
    have he (x : J → E) : x = ∑ j, x j • e j := by
      ext i
      simp [e,Finset.sum_apply,Pi.single_apply]
    have hl (x : J → E) : l x = ∑ j, l (e j) * x j := by
      conv_lhs => rw [he x]
      simp [map_sum,mul_comm]
    have hz : ∑ j, l (e j) • u j = 0 := by
      ext x
      have h' : l (P x) = 0 := DFunLike.congr_fun h x
      rw [hl] at h'
      simpa [LinearMap.sum_apply,P] using h'
    have hz' := Fintype.linearIndependent_iff.mp hu _ hz
    apply LinearMap.ext
    intro x
    rw [hl]
    simp [hz']
  choose b hb using fun j => hp (Pi.single j (1 : E))
  exact ⟨b,fun i j => by simpa [P,Pi.single_apply] using congrFun (hb j) i⟩

lemma expand {X : Type} [Fintype X] (n : ℕ) (p : Fin n → X → C) :
    (List.ofFn (fun i => ∑ x, p i x)).prod =
      ∑ f : Fin n → X, (List.ofFn fun i => p i (f i)).prod := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => p i.succ),sum_mul]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X)),Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro f _
    simp [Fin.consEquiv,List.ofFn_succ]

omit [Fintype J] in
lemma classify [Fintype I] [LinearOrder I] [LinearOrder J] [WellFoundedLT I]
    (w w' : I → J) (hw : StrictMono w) (hw' : StrictMono w')
    (σ : I → Option I) (h : ∀ r, ∃ i, σ i = some r) :
    (∃ τ : I ≃ I, (∀ i, σ i = some (τ i)) ∧ ∃ i, w' i ≠ w (τ i)) ∨
      w' = w ∧ σ = some := by
  classical
  choose f hf using h
  have hi : Function.Injective f := fun i j hij =>
    Option.some.inj ((hf i).symm.trans ((congrArg σ hij).trans (hf j)))
  let e := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have he (i : I) : σ i = some (e.symm i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    exact hf j
  by_cases hm : ∃ i, w' i ≠ w (e.symm i)
  · exact Or.inl ⟨e.symm,he,hm⟩
  push Not at hm
  have heq : w' = w := by
    apply (hw'.range_inj_of_wellFoundedLT hw).mp
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨e.symm i,(hm i).symm⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨e i,by rw [hm,e.symm_apply_apply]⟩
  subst w'
  exact Or.inr ⟨rfl,funext fun i => (he i).trans (congrArg some (hw.injective (hm i)).symm)⟩

end OrderedResolution

namespace OrderedResolution
variable {E C I J : Type} [Field E] [Ring C] [Algebra E C] [DecidableEq J]

structure Detector (E C I J : Type) [Field E] [Ring C] [Algebra E C] [DecidableEq J] where
  w : I → J
  s : E
  leg : I → J → C
  Z : I → Submodule E C
  cut : I → C →ₗ[E] C
  one : ∀ r, (1 : C) ∈ Z r
  other : ∀ r t j x, t ≠ r → x ∈ Z r → leg t j * x ∈ Z r
  kill : ∀ r x, x ∈ Z r → cut r x = 0
  preserve : ∀ r t x, t ≠ r → x ∈ Z t → cut r x ∈ Z t
  hit : ∀ r j x, x ∈ Z r → cut r (leg r j * x) = (if j = w r then s else 0) • x
  pass : ∀ r t j x, t ≠ r → cut r (leg t j * x) = -(leg t j * cut r x)

namespace Detector
variable (P : Detector E C I J)

noncomputable def val (l : List (I × J)) : C :=
  (l.map fun p => P.leg p.1 p.2).prod

noncomputable def read : List I → C →ₗ[E] C
  | [] => LinearMap.id
  | r :: rs => (read rs).comp (P.cut r)

lemma idle (l : List (I × J)) (r : I) (hr : r ∉ l.map Prod.fst) : P.val l ∈ P.Z r := by
  induction l with
  | nil => exact P.one r
  | cons x l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at hr
    exact P.other _ _ _ _ (Ne.symm hr.1) (ih hr.2)

lemma missed (rs : List I) (r : I) (hr : r ∈ rs) (x : C) (hx : x ∈ P.Z r) : P.read rs x = 0 := by
  induction rs generalizing x with
  | nil => simp at hr
  | cons t ts ih =>
    rw [read,LinearMap.comp_apply]
    by_cases ht : r = t
    · subst t
      rw [P.kill _ _ hx,map_zero]
    · exact ih ((List.mem_cons.mp hr).resolve_left ht) _ (P.preserve _ _ _ ht hx)

lemma remove (r : I) (l : List (I × J)) (hd : (l.map Prod.fst).Nodup) :
    ∃ (a : E) (k : List (I × J)), k ⊆ l ∧ (k.map Prod.fst).Nodup ∧
      P.cut r (P.val l) = a • P.val k ∧ (a ≠ 0 → (r,P.w r) ∈ l) := by
  induction l with
  | nil =>
    refine ⟨0,[],by simp,by simp,?_,by simp⟩
    rw [P.kill _ _ (P.idle _ _ (by simp)),zero_smul]
  | cons p l ih =>
    obtain ⟨t,j⟩ := p
    rw [List.map_cons,List.nodup_cons] at hd
    by_cases h : t = r
    · subst t
      refine ⟨if j = P.w r then P.s else 0,l,List.subset_cons_of_subset _ (by simp),hd.2,?_,?_⟩
      · exact P.hit _ _ _ (P.idle _ _ hd.1)
      · intro ha
        by_cases hj : j = P.w r
        · simp [hj]
        · simp [hj] at ha
    · obtain ⟨a,k,hk,hkd,hc,hh⟩ := ih hd.2
      refine ⟨-a,(t,j)::k,List.cons_subset_cons _ hk,?_,?_,?_⟩
      · rw [List.map_cons,List.nodup_cons]
        exact ⟨fun htk => hd.1 (List.map_subset _ hk htk),hkd⟩
      · change P.cut r (P.leg t j * P.val l) = (-a) • (P.leg t j * P.val k)
        rw [P.pass _ _ _ _ h,hc,mul_smul_comm,neg_smul]
      · intro ha
        exact List.mem_cons_of_mem _ (hh (by simpa using ha))

lemma mismatch (rs : List I) (r : I) (hr : r ∈ rs) (l : List (I × J))
    (hd : (l.map Prod.fst).Nodup) (hm : (r,P.w r) ∉ l) : P.read rs (P.val l) = 0 := by
  induction rs generalizing l with
  | nil => simp at hr
  | cons t ts ih =>
    obtain ⟨a,k,hk,hkd,hc,hh⟩ := P.remove t l hd
    rw [read,LinearMap.comp_apply,hc,map_smul]
    by_cases ha : a = 0
    · rw [ha,zero_smul]
    have ht : r ≠ t := fun he => hm (he.symm ▸ hh ha)
    rw [ih ((List.mem_cons.mp hr).resolve_left ht) k hkd (fun h => hm (hk h)),smul_zero]

lemma matched (rs : List I) (hd : rs.Nodup) :
    P.read rs (P.val (rs.map fun i => (i,P.w i))) = P.s ^ rs.length • (1 : C) := by
  induction rs with
  | nil => simp [read,val]
  | cons r rs ih =>
    obtain ⟨hr,hr'⟩ := List.nodup_cons.mp hd
    have hh : P.val (rs.map fun i => (i,P.w i)) ∈ P.Z r :=
      P.idle _ _ (by simpa [Function.comp_def] using hr)
    rw [read,LinearMap.comp_apply]
    change P.read rs (P.cut r (P.leg r (P.w r) * P.val (rs.map fun i => (i,P.w i)))) = _
    rw [P.hit _ _ _ hh,ite_eq_left rfl,map_smul,ih hr',smul_smul,List.length_cons,pow_succ']

end Detector
end OrderedResolution

namespace OrderedResolution.Detector
variable {E C : Type} [Field E] [Ring C] [Algebra E C] {n h : ℕ}
  (P : Detector E C (Fin n) (Fin h))

lemma coefficient (H : Fin h → C) (H₀ : Fin h → C)
    (hH : ∀ j, H j = H₀ j + ∑ r, P.leg r j)
    (h₀ : ∀ r j x, x ∈ P.Z r → H₀ j * x ∈ P.Z r)
    (hw : StrictMono P.w) (v : Fin n → Fin h) (hv : StrictMono v) :
    P.read (List.ofFn id) (List.ofFn fun i => H (v i)).prod =
      if v = P.w then P.s ^ n • (1 : C) else 0 := by
  classical
  let A := fun j : Fin h => fun r : Option (Fin n) => Option.elim r (H₀ j) (fun t => P.leg t j)
  have hA (j : Fin h) : H j = ∑ r, A j r := by rw [hH,Fintype.sum_option]; rfl
  have hr (r : Fin n) : r ∈ List.ofFn (id : Fin n → Fin n) := List.mem_ofFn.mpr ⟨r,rfl⟩
  have ht (σ : Fin n → Option (Fin n)) (τ : Fin n → Fin n)
      (hτ : ∀ i, σ i = some (τ i)) :
      (List.ofFn fun i => A (v i) (σ i)).prod =
        P.val (List.ofFn fun i => (τ i,v i)) := by
    simp [val,List.map_ofFn,Function.comp_def,hτ,A]
  have hb (σ : Fin n → Option (Fin n)) (hσ : ¬ (v = P.w ∧ σ = some)) :
      P.read (List.ofFn id) (List.ofFn fun i => A (v i) (σ i)).prod = 0 := by
    by_cases h : ∀ r, ∃ i, σ i = some r
    · obtain ⟨τ,hτ,i,hi⟩ := (classify _ _ hw hv σ h).resolve_right hσ
      rw [ht σ τ hτ]
      apply P.mismatch _ _ (hr (τ i))
      · rw [List.map_ofFn,List.nodup_ofFn]
        exact τ.injective
      · rw [List.mem_ofFn]
        rintro ⟨j,hj⟩
        obtain ⟨h1,h2⟩ := Prod.mk.inj hj
        obtain rfl := τ.injective h1
        exact hi h2
    · push Not at h
      obtain ⟨r,hr'⟩ := h
      apply P.missed _ _ (hr r)
      have hc : ∀ l : List C, (∀ x ∈ l, ∀ y ∈ P.Z r, x * y ∈ P.Z r) → l.prod ∈ P.Z r := by
        intro l
        induction l with
        | nil => intro _; exact P.one _
        | cons x l ih =>
          intro he
          exact he x (by simp) _ (ih fun y hy => he y (List.mem_cons_of_mem _ hy))
      apply hc
      intro x hx y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      cases hi : σ i with
      | none => exact h₀ _ _ _ hy
      | some t => exact P.other _ _ _ _ (fun he => hr' i (he ▸ hi)) hy
  simp_rw [hA]
  rw [expand,map_sum,Finset.sum_eq_single (some : Fin n → Option (Fin n))]
  · by_cases heq : v = P.w
    · rw [ht some id (fun _ => rfl)]
      have hd : (List.ofFn (id : Fin n → Fin n)).Nodup := List.nodup_ofFn.mpr Function.injective_id
      simpa [List.map_ofFn,Function.comp_def,heq] using P.matched _ hd
    · rw [hb _ (fun h => heq h.1)]
      simp [heq]
  · exact fun σ _ hσ => hb _ (fun h => hσ h.2)
  · simp

end OrderedResolution.Detector

theorem Conjectures.LanglandsBridges.OrderedPrimitiveProductsOnFullResolution : (by
  classical
  exact
    ∀ (E A R C S B : Type) [Field E] [CharZero E]
      [Ring A] [Algebra E A] [Ring R] [Algebra E R]
      [Ring C] [Algebra E C] [Nontrivial C]
      [AddCommGroup S] [Module E S] [AddCommGroup B] [Module E B]
      (h n : ℕ), 1 ≤ n → n ≤ h →
      let I := Fin n
      let J := Fin h
      let Word := {w : I → J // StrictMono w}
      ∀ (pull : A →ₐ[E] R) (push : R →ₗ[E] C)
        (H : ℕ → A →ₐ[E] C) (alpha : J → A) (s : E)
        (ord : J → S) (pair : S →ₗ[E] Module.Dual E B)
        (cup : J → Module.Dual E B)
        (leg : I → J → C) (zeroAt : I → Submodule E C)
        (contract : I → B → C →ₗ[E] C),
        s ≠ 0 → LinearIndependent E ord → Function.Injective pair →
        (∀ i b, cup i b = pair (ord i) b) →
        (∀ x, push (pull x) = H n x) →
        (∀ (r : I) i, H (r.val+1) (alpha i) = H r.val (alpha i) + s • leg r i) →
        (∀ r, (1 : C) ∈ zeroAt r) →
        (∀ r i x, (x ∈ zeroAt r → H 0 (alpha i) * x ∈ zeroAt r)) →
        (∀ r t i x, (t ≠ r → x ∈ zeroAt r → leg t i * x ∈ zeroAt r)) →
        (∀ r b x, (x ∈ zeroAt r → contract r b x = 0)) →
        (∀ r t b x, (t ≠ r → x ∈ zeroAt t → contract r b x ∈ zeroAt t)) →
        (∀ r b i x, (x ∈ zeroAt r → contract r b (leg r i * x) = cup i b • x)) →
        (∀ r t b i x, (t ≠ r → contract r b (leg t i * x) =
          -(leg t i * contract r b x))) →
        let mon := fun w : Word => (List.ofFn fun i : I => alpha (w.val i)).prod
        LinearIndependent E mon ∧
        LinearIndependent E (fun w => pull (mon w)) ∧
        LinearIndependent E (fun w => H n (mon w))) := by
  classical
  intro E A R C S B _ _ _ _ _ _ _ _ _ _ _ _ _ h n _ _ I J Word pull push H alpha s
    ord pair cup leg zeroAt contract hs hind hpair hcup hpush hdiff hone hzero hother
    hkill hpre hhit hpass mon
  have hc : LinearIndependent E cup := by
    rw [show cup = pair ∘ ord from funext fun j => LinearMap.ext (hcup j)]
    exact hind.map' pair (LinearMap.ker_eq_bot.mpr hpair)
  obtain ⟨b,hb⟩ := OrderedResolution.testing cup hc
  have hexp (j : J) : H n (alpha j) = H 0 (alpha j) + ∑ i : I, s • leg i j := by
    have hf (i : I) : s • leg i j = H (i.val+1) (alpha j) - H i.val (alpha j) := by
      rw [hdiff i,add_sub_cancel_left]
    simp_rw [hf]
    rw [Fin.sum_univ_eq_sum_range (fun i => H (i+1) (alpha j) - H i (alpha j)),
      Finset.sum_range_sub (fun i => H i (alpha j))]
    abel
  have hlin : LinearIndependent E (fun w => H n (mon w)) := by
    let _ : Fintype Word := Fintype.ofFinite _
    apply Fintype.linearIndependent_iff.mpr
    intro g hg w
    let P : OrderedResolution.Detector E C I J :=
      { w := w.val
        s := s
        leg := fun r j => s • leg r j
        Z := zeroAt
        cut := fun r => contract r (b (w.val r))
        one := hone
        other := by
          intro r t j x ht hx
          rw [smul_mul_assoc]
          exact (zeroAt r).smul_mem _ (hother _ _ _ _ ht hx)
        kill := fun r x => hkill r _ x
        preserve := fun r t x => hpre r t _ x
        hit := by
          intro r j x hx
          rw [smul_mul_assoc,map_smul,hhit _ _ _ _ hx,hb]
          by_cases hj : j = w.val r <;> simp [hj]
        pass := by
          intro r t j x ht
          rw [smul_mul_assoc,map_smul,hpass _ _ _ _ _ ht,smul_neg,smul_mul_assoc] }
    let L := P.read (List.ofFn id)
    have he (v : Word) :
        L (H n (mon v)) = if v = w then s^n • (1 : C) else 0 := by
      have ht := P.coefficient (fun j => H n (alpha j)) (fun j => H 0 (alpha j))
        hexp hzero w.property v.val v.property
      unfold mon
      rw [map_list_prod,List.map_ofFn]
      change L (List.ofFn fun i => H n (alpha (v.val i))).prod = _
      simp only [show (v = w) = (v.val = P.w) from propext Subtype.ext_iff]
      exact ht
    have hu := congrArg L hg
    rw [map_sum,map_zero,Finset.sum_eq_single w] at hu
    · rw [map_smul,he] at hu
      simp only [↓reduceIte] at hu
      exact (smul_eq_zero.mp hu).resolve_right (smul_ne_zero (pow_ne_zero _ hs) one_ne_zero)
    · intro v _ hv
      rw [map_smul,he]
      simp [hv]
    · simp
  have hp : LinearIndependent E (fun w => pull (mon w)) := by
    apply LinearIndependent.of_comp push
    simpa [Function.comp_def,hpush] using hlin
  exact ⟨LinearIndependent.of_comp pull.toLinearMap hp,hp,hlin⟩
