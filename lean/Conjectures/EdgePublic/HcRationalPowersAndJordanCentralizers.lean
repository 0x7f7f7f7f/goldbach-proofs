import Mathlib

section
open scoped Classical in
private theorem hcb43p0 : ((∀ (K:Type) [Field K] (n r:ℕ),
      let R:=Matrix (Fin n) (Fin n) K
      ∀ (G:Subgroup Rˣ) (s:Fin n → K) (x:R) (grp:Bool)
        (B M:Set R) (step:Fin r → K → G) (c:Fin r → K)
        (v:Fin r → K → R) (slot:R → Fin r → K),
      let diag:R:=Matrix.diagonal s
      let act:=fun (g:G) (y:R) => (g.val:R)*y*(↑(g.val⁻¹):R)
      let unit:R:=if grp then 1 else 0
      let op:=fun a b:R => if grp then a*b else a+b
      let u:=fun y => (List.ofFn (fun i => v i (slot y i))).foldr op unit
      x∈B → (grp=true → IsUnit diag) → unit∈M →
      (∀ a∈M,∀ b∈M,op a b∈M) →
      (∀ i, v i 0=unit ∧ (c i=0 → ∀ z,v i z∈M)) →
      (∀ z∈M,Commute diag z) →
      (∀ y∈B, y=op diag (u y) ∧ ∀ i j,j ≤ i → (u y-unit) i j=0) →
      (∀ i a y, y∈B → act (step i a) y∈B ∧
        slot (act (step i a) y) i=slot y i+c i*a ∧
        ∀ h < i, slot (act (step i a) y) h=slot y h) →
      ∃ g:G, act g x∈B ∧ (∀ i,c i≠0 → slot (act g x) i=0) ∧
        ∃ z∈M, act g x=op diag z ∧ Commute diag z ∧ (z-unit)^n=0 ∧
          x=op (act g⁻¹ diag) (act g⁻¹ z))) := by
  classical
  intro K _ n r R G s x grp B M step c v slot diag act unit op u hx _ hu hm hv hcomm hB hs
  have aid (y : R) : act 1 y = y := by simp [act]
  have amul (g h : G) (y : R) : act (g*h) y = act g (act h y) := by
    simp [act,mul_assoc]
  have elim (k : ℕ) (hk : k ≤ r) :
      ∃ g : G, act g x ∈ B ∧ ∀ i : Fin r, i.val < k → c i ≠ 0 → slot (act g x) i = 0 := by
    induction k with
    | zero => exact ⟨1,by rw [aid]; exact hx,by simp⟩
    | succ k ih =>
      obtain ⟨g,hg,hz⟩ := ih (by omega)
      let i : Fin r := ⟨k,hk⟩
      let a := -slot (act g x) i / c i
      obtain ⟨hmem,he,hprev⟩ := hs i a _ hg
      refine ⟨step i a * g,by rwa [amul],?_⟩
      intro j hj hc
      rw [amul]
      by_cases hji : j=i
      · subst j
        rw [he,show c i * a = -slot (act g x) i by unfold a; field_simp]
        exact add_neg_cancel _
      · have hlt : j.val < k := by
          have : j.val ≠ k := fun h => hji (Fin.ext h)
          omega
        rw [hprev j hlt]
        exact hz j hlt hc
  obtain ⟨g,hg,hz⟩ := elim r le_rfl
  have hz' (i : Fin r) := hz i i.isLt
  have fold (L : List R) (hL : ∀ a ∈ L, a ∈ M) : L.foldr op unit ∈ M := by
    induction L with
    | nil => exact hu
    | cons a L ih =>
      exact hm _ (hL a (List.mem_cons_self ..)) _ (ih fun t ht => hL t (List.mem_cons_of_mem _ ht))
  have hM : u (act g x) ∈ M := by
    apply fold
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    by_cases hc : c i = 0
    · exact (hv i).2 hc _
    · simp only [hz' i hc,(hv i).1,hu]
  obtain ⟨he,ht⟩ := hB _ hg
  refine ⟨g,hg,hz',_,hM,he,hcomm _ hM,?_,?_⟩
  · let A := u (act g x) - unit
    have hp (k : ℕ) (i j : Fin n) (hj : j.val < i.val + k) : (A^k) i j = 0 := by
      induction k generalizing i j with
      | zero =>
        rw [pow_zero,Matrix.one_apply_ne]
        intro heq
        subst j
        omega
      | succ k ih =>
        rw [pow_succ,Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro m _
        by_cases hm : j ≤ m
        · exact mul_eq_zero_of_right _ (ht m j hm)
        · exact mul_eq_zero_of_left (ih i m (by omega)) _
    exact Matrix.ext fun i j => hp n i j (by omega)
  · have hop (a b : R) : act g⁻¹ (op a b) = op (act g⁻¹ a) (act g⁻¹ b) := by
      unfold op
      split <;> simp [act,mul_assoc,mul_add,add_mul]
    rw [← hop, ← he, ← amul, inv_mul_cancel, aid]
end

section
namespace HCB43D
open Matrix

private theorem uniquePart {T : Type} [Field T] {n : ℕ}
    (A B U V : Matrix (Fin n) (Fin n) T)
    (P Q : (Matrix (Fin n) (Fin n) T)ˣ) (a b : Fin n → T)
    (hA : A = P.val * diagonal a * (P⁻¹).val)
    (hB : B = Q.val * diagonal b * (Q⁻¹).val)
    (hU : IsNilpotent U) (hV : IsNilpotent V)
    (ha : Commute A U) (hb : Commute B V)
    (he : A+U=B+V) : A=B := by
  classical
  let H := fun W : Matrix (Fin n) (Fin n) T => (P⁻¹).val * W * Q.val
  have hH (W : Matrix (Fin n) (Fin n) T) (i j : Fin n) :
      (a i - b j) * H W i j = H (A*W-W*B) i j := by
    have hu : (P⁻¹).val * A = diagonal a * (P⁻¹).val := by
      rw [hA,← mul_assoc,← mul_assoc,Units.inv_mul,one_mul]
    have hv : B * Q.val = Q.val * diagonal b := by
      rw [hB,mul_assoc,Units.inv_mul,mul_one]
    have how : H (A*W-W*B) = diagonal a * H W - H W * diagonal b := by
      unfold H
      rw [mul_sub,sub_mul,← mul_assoc _ A,hu,mul_assoc _ (W*B),mul_assoc W B,hv]
      simp only [mul_assoc]
    rw [how,Matrix.sub_apply,diagonal_mul,mul_diagonal,sub_mul,mul_comm (b j)]
  obtain ⟨r,hr⟩ := hU
  obtain ⟨s,hs⟩ := hV
  have hzero : H (A-B) = 0 := by
    ext i j
    rw [Matrix.zero_apply,← show A*1-1*B=A-B by simp,← hH]
    by_cases h : a i = b j
    · rw [h,sub_self,zero_mul]
    have hi (m k l : ℕ) (hh : r+s ≤ k+l+m) : H (U^k*V^l) i j = 0 := by
      induction m generalizing k l with
      | zero =>
        by_cases hk : r ≤ k
        · rw [pow_eq_zero_of_le hk hr]
          simp [H]
        have hl : s ≤ l := by omega
        rw [pow_eq_zero_of_le hl hs]
        simp [H]
      | succ m ih =>
        have hx : A-B=V-U := by exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
        have hy : A*(U^k*V^l)-(U^k*V^l)*B = U^k*V^(l+1)-U^(k+1)*V^l := by
          calc
            _ = U^k*(A-B)*V^l := by
              rw [mul_sub,sub_mul,← (ha.pow_right k).eq,mul_assoc _ B, (hb.pow_right l).eq]
              simp only [mul_assoc]
            _ = _ := by rw [hx,mul_sub,sub_mul,pow_succ' V,pow_succ U,mul_assoc]
        apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr h)
        rw [hH,hy]
        have hsub (X Y : Matrix (Fin n) (Fin n) T) : H (X-Y)=H X-H Y := by
          simp only [H,mul_sub,sub_mul]
        rw [hsub,Matrix.sub_apply,ih k (l+1) (by omega),ih (k+1) l (by omega),sub_zero]
    have h₀ : H 1 i j = 0 := by simpa using hi (r+s) 0 0 (by omega)
    rw [h₀,mul_zero]
  have hz := congrArg (fun W : Matrix (Fin n) (Fin n) T => P.val * W * (Q⁻¹).val) hzero
  simp only [H,← mul_assoc,Units.mul_inv,one_mul,mul_zero,zero_mul] at hz
  rw [mul_assoc,Units.mul_inv,mul_one] at hz
  exact sub_eq_zero.mp hz

end HCB43D

open scoped Classical in
private theorem hcb43p1 : ((∀ (F K:Type) [Field F] [CharZero F] [Field K] [Algebra F K]
      [IsAlgClosure F K] (n:ℕ) (grp:Bool),
      let R:=Matrix (Fin n) (Fin n) K
      let rat:=fun X:R => ∃ Y:Matrix (Fin n) (Fin n) F, Y.map (algebraMap F K)=X
      let jordan:=fun (x s u:R) =>
        (∃ g:Rˣ, ∃ e:Fin n → K, s=(g:R)*Matrix.diagonal e*(↑g⁻¹:R)) ∧
        Commute s u ∧ (if grp then IsUnit s ∧ (u-1)^n=0 ∧ x=s*u else u^n=0 ∧ x=s+u)
      ∀ x s u:R, jordan x s u → rat x →
        (∀ a b,jordan x a b → a=s ∧ b=u) ∧ rat s ∧ rat u)) := by
  classical
  intro F K _ _ _ _ _ n grp R rat jordan x s u hsu hx
  have ep (a b : R) (hab : jordan x a b) :
      ∃ U : R, IsNilpotent U ∧ Commute a U ∧ x=a+U := by
    obtain ⟨_,hc,he⟩ := hab
    split_ifs at he
    · have hcb := hc.sub_right (Commute.one_right a)
      refine ⟨a*(b-1), hcb.isNilpotent_mul_left ⟨n,he.2.1⟩,
        (Commute.refl a).mul_right hcb, ?_⟩
      rw [he.2.2,mul_sub,mul_one,add_sub_cancel]
    exact ⟨b,⟨n,he.1⟩,hc,he.2⟩
  have hu (a b : R) (hab : jordan x a b) : a=s ∧ b=u := by
    obtain ⟨U,hU,hc,hxU⟩ := ep a b hab
    obtain ⟨V,hV,hd,hxV⟩ := ep s u hsu
    obtain ⟨⟨P,e,hP⟩,_,h₁⟩ := hab
    obtain ⟨⟨Q,f,hQ⟩,_,h₂⟩ := hsu
    have he := HCB43D.uniquePart a s U V P Q e f hP hQ hU hV hc hd (hxU.symm.trans hxV)
    refine ⟨he, ?_⟩
    rw [he] at h₁
    split_ifs at h₁ h₂
    · exact h₂.1.mul_left_cancel (h₁.2.2.symm.trans h₂.2.2)
    exact add_left_cancel (h₁.2.symm.trans h₂.2)
  let φ := fun σ : K ≃ₐ[F] K => (σ.toAlgHom.toRingHom.mapMatrix : R →+* R)
  have hf (σ : K ≃ₐ[F] K) : φ σ s=s ∧ φ σ u=u := by
    have hfix : φ σ x = x := by
      obtain ⟨Y,rfl⟩ := hx
      ext i j
      exact σ.commutes (Y i j)
    apply hu
    obtain ⟨⟨P,e,hP⟩,hc,he⟩ := hsu
    refine ⟨⟨Units.map (φ σ).toMonoidHom P,σ ∘ e,?_⟩,hc.map _,?_⟩
    · have hD : φ σ (Matrix.diagonal e) = Matrix.diagonal (σ ∘ e) :=
        Matrix.diagonal_map (map_zero σ)
      rw [hP,map_mul,map_mul,hD]
      rfl
    split_ifs at he ⊢
    · refine ⟨he.1.map _,?_,?_⟩
      · rw [← map_one (φ σ),← map_sub,← map_pow,he.2.1,map_zero]
      rw [← map_mul,← he.2.2,hfix]
    refine ⟨?_,?_⟩
    · rw [← map_pow,he.1,map_zero]
    rw [← map_add,← he.2,hfix]
  have hr (A : R) (ha : ∀ σ, φ σ A = A) : rat A := by
    let : IsGalois F K := IsGalois.mk
    have h (i j : Fin n) : ∃ y : F, algebraMap F K y = A i j := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (A i j)).mpr
      intro σ
      exact congrArg (fun M : R => M i j) (ha σ)
    choose Y hY using h
    exact ⟨Matrix.of Y,Matrix.ext fun i j => hY i j⟩
  exact ⟨hu,hr s (fun σ => (hf σ).1),hr u (fun σ => (hf σ).2)⟩
end

section
private lemma hc43conj {M:Type} [Monoid M] (g:Mˣ) (X Y:M) :
    Commute X ((g:M)*Y*(↑g⁻¹:M)) ↔ Commute ((↑g⁻¹:M)*X*(g:M)) Y := by
  constructor
  · intro h
    have he := congrArg (fun z => (↑g⁻¹:M)*z*(g:M)) h.eq
    simpa only [Commute,SemiconjBy,mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul,mul_one] using he
  · intro h
    have he := congrArg (fun z => (g:M)*z*(↑g⁻¹:M)) h.eq
    simpa only [Commute,SemiconjBy,mul_assoc,Units.mul_inv_cancel_left,Units.mul_inv,mul_one] using he

private lemma hc43diag {K A:Type} [Field K] [CommRing A] (f:K →+* A)
    {n m:ℕ} (e:Fin n→K) (hf:Function.Injective (fun a:K => a^m))
    (X:Matrix (Fin n) (Fin n) A) :
    Commute X (Matrix.diagonal (fun i => f (e i ^ m))) →
    Commute X (Matrix.diagonal (fun i => f (e i))) := by
  intro h
  show X * _ = _ * X
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he:e j=e i
  · rw [he,mul_comm]
  have hunit : IsUnit (f (e j ^ m - e i ^ m)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hf.ne he))).map f
  have hh := congrArg (fun z:Matrix (Fin n) (Fin n) A => z i j) h.eq
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hh
  have hx : X i j = 0 := by
    apply hunit.mul_left_inj.mp
    rw [zero_mul,map_sub,mul_sub,hh,mul_comm (X i j),sub_self]
  rw [hx,zero_mul,mul_zero]


open scoped Classical in
private theorem hcb43p2 : ((∀ (F K:Type) [Field F] [Field K] [Algebra F K]
      (p:ℕ) [Fact p.Prime] [CharP K p] (n b:ℕ) (grp:Bool),
      let R:=Matrix (Fin n) (Fin n) K
      ∀ (g:Rˣ) (e:Fin n → K) (x u:R)
        (M:Set (Matrix (Fin n) (Fin n) F)),
      let s: R:=(g:R)*Matrix.diagonal e*(↑g⁻¹:R)
      Commute s u → IsNilpotent u → n≤p^b →
      x=(if grp then s*(1+u) else s+u) →
      (∀ y∈M,y^p∈M) → (∃ y∈M,y.map (algebraMap F K)=x) →
      Function.Injective (fun a:K => a^(p^b)) ∧ x^(p^b)=s^(p^b) ∧
      ∃ y∈M,y.map (algebraMap F K)=s^(p^b) ∧
        ∀ (A:Type) [CommRing A] [Algebra K A] (X:Matrix (Fin n) (Fin n) A),
        (Commute X (s.map (algebraMap K A)) ↔
        Commute X (y.map ((algebraMap K A).comp (algebraMap F K)))))) := by
  classical
  intro F K _ _ _ p _ _ n b grp R g e x u M s hsu hnu hn hx hM h
  have hf : Function.Injective (fun a:K => a^(p^b)) := by
    intro a c he
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=p^b)
    rw [sub_pow_char_pow a c b (p:=p),sub_eq_zero]
    exact he
  have hpow : x^(p^b) = s^(p^b) := by
    by_cases h0:n=0
    · subst n
      exact Subsingleton.elim _ _
    have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    have hu : u^n = 0 := by
      have hch := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnu).eq_zero
      have he := Matrix.aeval_self_charpoly u
      rw [sub_eq_zero.mp hch,map_pow,Polynomial.aeval_X,Fintype.card_fin] at he
      exact he
    have hu' : u^(p^b) = 0 := pow_eq_zero_of_le hn hu
    rw [hx]
    split
    · rw [((Commute.one_right s).add_right hsu).mul_pow, add_pow_char_pow_of_commute p b (Commute.one_left u),hu',one_pow,add_zero,mul_one]
    · rw [add_pow_char_pow_of_commute p b hsu,hu',add_zero]
  refine ⟨hf,hpow,?_⟩
  obtain ⟨y,hy,hyx⟩ := h
  have hb (k:ℕ) : y^(p^k)∈M := by
    induction k with
    | zero => simpa using hy
    | succ k ih => rw [pow_succ,pow_mul]; exact hM _ ih
  have he : (y^(p^b)).map (algebraMap F K) = s^(p^b) := by
    rw [← RingHom.mapMatrix_apply,map_pow,RingHom.mapMatrix_apply,hyx,hpow]
  refine ⟨y^(p^b),hb b,he,?_⟩
  intro A _ _ X
  let f := algebraMap K A
  let g' : (Matrix (Fin n) (Fin n) A)ˣ := Units.map f.mapMatrix.toMonoidHom g
  change Commute X (f.mapMatrix s) ↔
    Commute X (f.mapMatrix ((y^(p^b)).map (algebraMap F K)))
  rw [he]
  constructor
  · intro h
    rw [map_pow]
    exact h.pow_right _
  · intro h
    unfold s at h ⊢
    rw [Units.conj_pow,Matrix.diagonal_pow,map_mul,map_mul] at h
    rw [map_mul,map_mul]
    change Commute X ((g':Matrix (Fin n) (Fin n) A) * (Matrix.diagonal e).map f * (g'⁻¹).val)
    change Commute X ((g':Matrix (Fin n) (Fin n) A) * (Matrix.diagonal (e^(p^b))).map f * (g'⁻¹).val) at h
    rw [Matrix.diagonal_map (map_zero f),hc43conj] at h ⊢
    exact hc43diag f e hf _ h
end

section
section
namespace B43A

theorem atom {R K : Type} [CommRing R] [IsNoetherianRing R] [Field K] (ev : R →+* K) :
    ∃ e : R, e*e=e ∧ ev e=1 ∧ ∀ f : R, f*f=f → ev f=1 → e*f=e := by
  let I := fun a : R => LinearMap.ker (LinearMap.mul R R a)
  let S : Set (Submodule R R) := {J | ∃ a : R, a*a=a ∧ ev a=1 ∧ J=I a}
  have hS : S.Nonempty := ⟨I 1,1,one_mul _,map_one ev,rfl⟩
  obtain ⟨_,⟨e,he,hev,rfl⟩,hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hS
  refine ⟨e,he,hev,?_⟩
  intro f hf hfv
  have hef : e*f*(e*f)=e*f := by rw [mul_mul_mul_comm,he,hf]
  have hsub : I e ≤ I (e*f) := by
    intro x hx
    change e*x=0 at hx
    change e*f*x=0
    rw [mul_comm e, mul_assoc,hx,mul_zero]
  have heq := eq_of_le_of_not_lt hsub
    (hmax _ ⟨e*f,hef,by rw [map_mul,hev,hfv,one_mul],rfl⟩)
  have ha : 1-e*f ∈ I e := by
    rw [heq]
    change e*f*(1-e*f)=0
    rw [mul_sub,mul_one,hef,sub_self]
  change e*(1-e*f)=0 at ha
  rw [mul_sub,mul_one,← mul_assoc,he] at ha
  exact (sub_eq_zero.mp ha).symm

end B43A
end
section
open scoped TensorProduct
namespace B43A
variable (F K : Type) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
private theorem alglift (T L : Type) [Field T] [Field L] [Algebra T L] [IsAlgClosed L] :
    Nonempty (AlgebraicClosure T →ₐ[T] L) := ⟨IsAlgClosed.lift⟩
theorem ins : IsPurelyInseparable F (IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K))) := by
  let T := IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K))
  apply (isPurelyInseparable_iff_subsingleton_emb F T).mpr
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨ι⟩ := alglift T K
  have fix (φ : Field.Emb F T) (x : T) : ι (φ x) = x.val := by
    let ψ := (ι.restrictScalars F).comp φ
    let σ : K ≃ₐ[F] K := AlgEquiv.ofBijective (ψ.liftNormal K)
      (AlgHom.normal_bijective F K K _)
    have hs : σ x.val = x.val :=
      (IntermediateField.mem_fixedField_iff _ _).mp x.property σ (Subgroup.mem_top _)
    have hh : σ x.val = ι (φ x) := ψ.liftNormal_commutes K x
    exact hh.symm.trans hs
  refine ⟨fun φ ψ => AlgHom.ext fun x => ι.injective ((fix φ x).trans (fix ψ x).symm)⟩
variable (A : Type) [CommRing A] [Algebra F A]
private lemma apow {k B C : Type} [Field k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (f : B →ₐ[k] C) (x : B) (n : ℕ) : f (x^n) = f x^n := map_pow f x n
theorem des (e : K ⊗[F] A) (he : e*e=e)
    (hf : ∀ σ:K ≃ₐ[F] K,Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A) e=e) :
    ∃ a : A, (1:K) ⊗ₜ[F] a = e := by
  classical
  let T := IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K))
  have : IsPurelyInseparable F T := ins F K
  let b := Module.Free.chooseBasis F A
  let c := b.baseChange K
  have ht (i) : c.repr e i ∈ T := by
    refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ => ?_
    have equiv (x:K ⊗[F] A) : σ (c.repr x i) =
        c.repr (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A) x) i := by
      induction x with
      | tmul x y => simp [c,Algebra.TensorProduct.map_tmul]
      | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    rw [equiv,hf σ]
  let f : A ⊗[F] T →ₐ[F] K ⊗[F] A :=
    (Algebra.TensorProduct.map T.val (AlgHom.id F A)).comp
      (Algebra.TensorProduct.comm F A T).toAlgHom
  let d : A ⊗[F] T := ∑ i ∈ (c.repr e).support,b i ⊗ₜ[F] (⟨c.repr e i,ht i⟩ : T)
  have hd : f d=e := by
    unfold d
    rw [map_sum]
    refine Eq.trans ?_ (c.linearCombination_repr e)
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    change (c.repr e i) ⊗ₜ[F] (b i) = c.repr e i • c i
    simp [c,TensorProduct.smul_tmul']
  obtain ⟨n,hn,a,ha⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct d
  refine ⟨a,?_⟩
  change a ⊗ₜ[F] (1:T) = d^n at ha
  have hfa : f (a ⊗ₜ[F] (1:T)) = (1:K) ⊗ₜ[F] a := by
    change (T.val (1:T)) ⊗ₜ[F] a=_
    rw [map_one]
  rw [← hfa]
  rw [ha,apow f d n,hd]
  exact IsIdempotentElem.pow_eq he hn.ne'
end B43A
end
section
open scoped TensorProduct
set_option maxHeartbeats 1000000 in

open scoped Classical in
private theorem hcb43p3 : ((∀ (F K A:Type) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
      [CommRing A] [Algebra F A] [Algebra.FiniteType F A] (ε:A →ₐ[F] F),
      let R:=TensorProduct F K A
      let ev:R →ₐ[F] K:=Algebra.TensorProduct.lift (AlgHom.id F K)
        ((IsScalarTower.toAlgHom F F K).comp ε) (fun _ _ => Commute.all _ _)
      let base:A →ₐ[F] R:=Algebra.TensorProduct.includeRight
      ∃! e:A,e*e=e ∧ ε e=1 ∧ ∀ f:R,f*f=f → ev f=1 → base e*f=base e)) := by
  classical
  intro F K A _ _ _ _ _ _ _ ε R ev base
  have : IsNoetherianRing (K ⊗[F] A) := Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨e,he,hε,hm⟩ := B43A.atom ev.toRingHom
  change ev e=1 at hε
  let s := fun σ : K ≃ₐ[F] K => Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F A)
  have heq (σ:K ≃ₐ[F] K) (x : K ⊗[F] A) : ev (s σ x) = σ (ev x) := by
    induction x with
    | tmul k a =>
      change σ k * algebraMap F K (ε a) = σ (k * algebraMap F K (ε a))
      rw [map_mul,σ.commutes]
    | add x y hx hy => simp only [map_add,hx,hy]
  have hfix (σ:K ≃ₐ[F] K) : e*s σ e=e := by
    apply hm
    · rw [← map_mul,he]
    · change ev (s σ e) = 1
      rw [heq,hε,map_one]
  have hfix' (σ:K ≃ₐ[F] K) : s σ e=e := by
    have hi (x:K ⊗[F] A) : s σ (s σ.symm x)=x := by
      induction x with
      | tmul k a => simp [s]
      | add x y hx hy => simp only [map_add,hx,hy]
    have ht := congrArg (s σ) (hfix σ.symm)
    rw [map_mul,hi,mul_comm,hfix] at ht
    exact ht.symm
  obtain ⟨a,ha⟩ := B43A.des F K A e he hfix'
  change base a=e at ha
  have hi : Function.Injective base :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F K).injective
  have hbase (b:A) : ev (base b) = algebraMap F K (ε b) := by
    change ev ((1:K) ⊗ₜ[F] b)=_
    change (1:K)*algebraMap F K (ε b)=_
    rw [one_mul]
  refine ⟨a,⟨hi ?_,(algebraMap F K).injective ?_,?_⟩,?_⟩
  · rw [map_mul,ha,he]
  · rw [←hbase,ha,hε,map_one]
  · intro f h1 h2
    rw [ha]
    exact hm _ h1 h2
  · rintro b ⟨hb,hb',hbf⟩
    have ht := hbf e he hε
    have hs := hm (base b) (by rw [←map_mul,hb]) (by
      change ev (base b)=1
      rw [hbase,hb',map_one])
    apply hi
    rw [ha,←ht,mul_comm,hs]
end
end

section
open scoped Classical in
private theorem hcb43p4 : ((∀ (G:Type) [Group G] [TopologicalSpace G] (Z:Set G)
      (σ:G ≃ₜ G), 1∈Z → σ 1=1 → σ '' Z=Z →
      σ '' connectedComponentIn Z 1=connectedComponentIn Z 1)) := by
  classical
  intro G _ _ Z σ h h1 hZ
  rw [σ.image_connectedComponentIn h,h1,hZ]
end

section
open scoped Classical in
private theorem hcb43p5 : (∀ (G V W:Type) [Group G] [Group V] [Group W] (M T:Subgroup G),
      let N:=Subgroup.normalizer (T:Set G)
      let H:=M⊓N
      T≤M →
      ∀ (a:H →* V) (b:N →* W), Function.Surjective a → Function.Surjective b →
      (∀ x:H, a x=1 ↔ x.val∈T) → (∀ x:N, b x=1 ↔ x.val∈T) →
      ∃ f:V →* W, Function.Injective f ∧ ∀ g:H,
        f (a g)=b ⟨g.val,g.property.2⟩) := by
  classical
  intro G V W _ _ _ M T N H _ a b ha _ h1 h2
  let j : H →* N := Subgroup.inclusion (show H ≤ N from inf_le_right)
  let c := b.comp j
  have hk (x:H) : a x=1 ↔ c x=1 := (h1 x).trans (h2 (j x)).symm
  have hle : a.ker ≤ c.ker := fun x hx => (hk x).mp hx
  let f := a.liftOfSurjective ha ⟨c,hle⟩
  have hf (x:H) : f (a x)=c x := MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨f,(MonoidHom.ker_eq_bot_iff f).mp ?_,hf⟩
  refine eq_bot_iff.mpr ?_
  intro v hv
  obtain ⟨x,rfl⟩ := ha v
  exact (hk x).mpr ((hf x).symm.trans (MonoidHom.mem_ker.mp hv))
end

theorem Conjectures.EdgePublic.HcRationalPowersAndJordanCentralizers : (by
  classical
  exact ((∀ (K:Type) [Field K] (n r:ℕ),
      let R:=Matrix (Fin n) (Fin n) K
      ∀ (G:Subgroup Rˣ) (s:Fin n → K) (x:R) (grp:Bool)
        (B M:Set R) (step:Fin r → K → G) (c:Fin r → K)
        (v:Fin r → K → R) (slot:R → Fin r → K),
      let diag:R:=Matrix.diagonal s
      let act:=fun (g:G) (y:R) => (g.val:R)*y*(↑(g.val⁻¹):R)
      let unit:R:=if grp then 1 else 0
      let op:=fun a b:R => if grp then a*b else a+b
      let u:=fun y => (List.ofFn (fun i => v i (slot y i))).foldr op unit
      x∈B → (grp=true → IsUnit diag) → unit∈M →
      (∀ a∈M,∀ b∈M,op a b∈M) →
      (∀ i, v i 0=unit ∧ (c i=0 → ∀ z,v i z∈M)) →
      (∀ z∈M,Commute diag z) →
      (∀ y∈B, y=op diag (u y) ∧ ∀ i j,j ≤ i → (u y-unit) i j=0) →
      (∀ i a y, y∈B → act (step i a) y∈B ∧
        slot (act (step i a) y) i=slot y i+c i*a ∧
        ∀ h < i, slot (act (step i a) y) h=slot y h) →
      ∃ g:G, act g x∈B ∧ (∀ i,c i≠0 → slot (act g x) i=0) ∧
        ∃ z∈M, act g x=op diag z ∧ Commute diag z ∧ (z-unit)^n=0 ∧
          x=op (act g⁻¹ diag) (act g⁻¹ z)) ∧
    (∀ (F K:Type) [Field F] [CharZero F] [Field K] [Algebra F K]
      [IsAlgClosure F K] (n:ℕ) (grp:Bool),
      let R:=Matrix (Fin n) (Fin n) K
      let rat:=fun X:R => ∃ Y:Matrix (Fin n) (Fin n) F, Y.map (algebraMap F K)=X
      let jordan:=fun (x s u:R) =>
        (∃ g:Rˣ, ∃ e:Fin n → K, s=(g:R)*Matrix.diagonal e*(↑g⁻¹:R)) ∧
        Commute s u ∧ (if grp then IsUnit s ∧ (u-1)^n=0 ∧ x=s*u else u^n=0 ∧ x=s+u)
      ∀ x s u:R, jordan x s u → rat x →
        (∀ a b,jordan x a b → a=s ∧ b=u) ∧ rat s ∧ rat u) ∧
    (∀ (F K:Type) [Field F] [Field K] [Algebra F K]
      (p:ℕ) [Fact p.Prime] [CharP K p] (n b:ℕ) (grp:Bool),
      let R:=Matrix (Fin n) (Fin n) K
      ∀ (g:Rˣ) (e:Fin n → K) (x u:R)
        (M:Set (Matrix (Fin n) (Fin n) F)),
      let s: R:=(g:R)*Matrix.diagonal e*(↑g⁻¹:R)
      Commute s u → IsNilpotent u → n≤p^b →
      x=(if grp then s*(1+u) else s+u) →
      (∀ y∈M,y^p∈M) → (∃ y∈M,y.map (algebraMap F K)=x) →
      Function.Injective (fun a:K => a^(p^b)) ∧ x^(p^b)=s^(p^b) ∧
      ∃ y∈M,y.map (algebraMap F K)=s^(p^b) ∧
        ∀ (A:Type) [CommRing A] [Algebra K A] (X:Matrix (Fin n) (Fin n) A),
        (Commute X (s.map (algebraMap K A)) ↔
        Commute X (y.map ((algebraMap K A).comp (algebraMap F K))))) ∧
    (∀ (F K A:Type) [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
      [CommRing A] [Algebra F A] [Algebra.FiniteType F A] (ε:A →ₐ[F] F),
      let R:=TensorProduct F K A
      let ev:R →ₐ[F] K:=Algebra.TensorProduct.lift (AlgHom.id F K)
        ((IsScalarTower.toAlgHom F F K).comp ε) (fun _ _ => Commute.all _ _)
      let base:A →ₐ[F] R:=Algebra.TensorProduct.includeRight
      ∃! e:A,e*e=e ∧ ε e=1 ∧ ∀ f:R,f*f=f → ev f=1 → base e*f=base e) ∧
    (∀ (G:Type) [Group G] [TopologicalSpace G] (Z:Set G)
      (σ:G ≃ₜ G), 1∈Z → σ 1=1 → σ '' Z=Z →
      σ '' connectedComponentIn Z 1=connectedComponentIn Z 1) ∧
    ∀ (G V W:Type) [Group G] [Group V] [Group W] (M T:Subgroup G),
      let N:=Subgroup.normalizer (T:Set G)
      let H:=M⊓N
      T≤M →
      ∀ (a:H →* V) (b:N →* W), Function.Surjective a → Function.Surjective b →
      (∀ x:H, a x=1 ↔ x.val∈T) → (∀ x:N, b x=1 ↔ x.val∈T) →
      ∃ f:V →* W, Function.Injective f ∧ ∀ g:H,
        f (a g)=b ⟨g.val,g.property.2⟩)) := by
  exact ⟨hcb43p0, hcb43p1, hcb43p2, hcb43p3, hcb43p4, hcb43p5⟩
