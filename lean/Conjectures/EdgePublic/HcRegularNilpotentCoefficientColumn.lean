import Mathlib

section
open scoped Classical in
private theorem hcc0p0 : ((∀ (S L Z:Type) [Group S] [Fintype S] [AddCommGroup L] [Module ℂ L]
  [FiniteDimensional ℂ L] [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  (br:L →ₗ[ℂ] L →ₗ[ℂ] L) (A:S →* (L ≃ₗ[ℂ] L))
  (C:Z →ₗ[ℂ] Z →ₗ[ℂ] ℂ),
  let κ:=fun x y:L => LinearMap.trace ℂ L ((br x)*(br y))
  let V:=ℂ×Z×L
  let ρ:=fun (g:S) (x:V) => (x.1,x.2.1,A g x.2.2)
  let B:=fun x y:V => x.1*y.1+C x.2.1 y.2.1+κ x.2.2 y.2.2
  (∀ g x y,A g (br x y)=br (A g x) (A g y)) →
  (∀ x,(∀ y,κ x y=0) → x=0) → (∀ z,(∀ y,C z y=0) → z=0) →
  (∀ g x y,B (ρ g x) (ρ g y)=B x y) ∧
  (∀ x,(∀ y,B x y=0) → x=0) ∧
  ∃ e:V ≃ₗ[ℂ] (V →ₗ[ℂ] ℂ),(∀ x y,e x y=B x y) ∧
    ∀ g x y,e (ρ g x) y=e x (ρ g⁻¹ y))) := by
  classical
  intro S L Z _ _ _ _ _ _ _ _ br A C κ V ρ B ha hk hc
  have hκ (g : S) (x y : L) : κ (A g x) (A g y) = κ x y := by
    have he : br (A g x) * br (A g y) = (A g).conj (br x * br y) := by
      ext z
      rw [LinearEquiv.conj_apply_apply, mul_apply_eq_comp, mul_apply_eq_comp, ha, ha,
        LinearEquiv.apply_symm_apply]
    unfold κ
    rw [he,LinearMap.trace_conj']
  have hinv (g : S) (x y : V) : B (ρ g x) (ρ g y) = B x y := by
    simp only [B,ρ,hκ]
  have hn (x : V) (h : ∀ y, B x y = 0) : x = 0 := by
    rcases x with ⟨s,z,l⟩
    have hs : s = 0 := by simpa [B,κ] using h (1,0,0)
    have hz : z = 0 := hc z fun u => by simpa [B,κ] using h (0,u,0)
    have hl : l = 0 := hk l fun u => by simpa [B] using h (0,0,u)
    rw [hs,hz,hl]
    rfl
  let f : V →ₗ[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ B
    (by intros; simp [B,κ,V,add_mul]; ring)
    (by intros; simp [B,κ,V]; ring)
    (by intros; simp [B,κ,V,mul_add]; ring)
    (by intros; simp [B,κ,V]; ring)
  have hf : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hn
    intro v
    change f (x-y) v = 0
    rw [map_sub,hxy,sub_self,LinearMap.zero_apply]
  have hd : Module.finrank ℂ V = Module.finrank ℂ (V →ₗ[ℂ] ℂ) := by
    rw [Module.finrank_linearMap_self]
  refine ⟨hinv,hn,f.linearEquivOfInjective hf hd,fun _ _ => rfl,?_⟩
  intro g x y
  have he : ρ g (ρ g⁻¹ y) = y := by
    rcases y with ⟨s,z,l⟩
    simp [ρ]
  change B (ρ g x) y = B x (ρ g⁻¹ y)
  simpa only [he] using hinv g x (ρ g⁻¹ y)
end

section
open scoped Classical in
private theorem hcPower : ∀ (S:Type) [Group S] [Fintype S]
 (n m:ℕ) (ρ:S →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
 (A:(Matrix (Fin n) (Fin n) ℂ)ˣ),
 let J:=Fin m → Fin n
 let R:=Matrix J J ℂ
 let power:Matrix (Fin n) (Fin n) ℂ → Matrix J J ℂ:=fun (H:Matrix (Fin n) (Fin n) ℂ) => (fun x y:J => ∏ a:Fin m,H (x a) (y a):R)
 let V:S → Matrix J J ℂ:=fun g => power (ρ g)
 let dual:S → Matrix J J ℂ:=fun g:S => Matrix.transpose (V g⁻¹)
 (∀ g,(ρ g:Matrix (Fin n) (Fin n) ℂ).transpose*
   (A:Matrix (Fin n) (Fin n) ℂ)*(ρ g:Matrix (Fin n) (Fin n) ℂ)=A) →
 (∃ Q:Rˣ,(Q:R)=power A ∧ ∀ g,(Q:R)*V g=dual g*(Q:R)) := by
  classical
  intro S _ _ n m ρ A J R power V dual hA
  let M := Matrix (Fin n) (Fin n) ℂ
  have hmul (X Y : Matrix (Fin n) (Fin n) ℂ) : power (X*Y) = power X * power Y := by
    ext x y
    change (∏ i, (X*Y) (x i) (y i)) = (power X * power Y) x y
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum (κ := fun _ : Fin m => Fin n) (fun i j => X (x i) j * Y j (y i))]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.prod_mul_distrib]
  have hone : power 1 = 1 := by
    ext x y
    change (∏ i, (1 : Matrix (Fin n) (Fin n) ℂ) (x i) (y i)) = (1 : Matrix J J ℂ) x y
    by_cases he : x = y
    · subst y
      simp
    · rw [Matrix.one_apply, ite_eq_right he]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have htr (X : M) : power X.transpose = (power X).transpose := rfl
  refine ⟨⟨power A, power (↑A⁻¹ : M), ?_, ?_⟩, rfl, ?_⟩
  · rw [← hmul, Units.mul_inv, hone]
  · rw [← hmul, Units.inv_mul, hone]
  · intro g
    have h := congrArg (fun X : M => X * (ρ g : M)) (hA g⁻¹)
    rw [mul_assoc _ (ρ g⁻¹ : M) (ρ g : M),map_inv,Units.inv_mul,mul_one] at h
    change power A * power (ρ g) = (power (ρ g⁻¹)).transpose * power A
    rw [← htr, ← hmul, ← hmul, map_inv, h]

private theorem hcCount (I : Type) [DecidableEq I] (i:I) (b:I → ℕ) (len:I → ℕ)
    (factor:∀ j,Fin (len j) → I) (c:I → ℂ) (u:I → ℕ → ℂ) (B:I → I → ℕ) :
    0<b i → (∀ j,j≠i → b j=0) → (∀ j,c j=b j) → (∀ j,u j 0=0) →
    (∀ j,∀ k:Fin (len j),u j (k.val+1)=u j k.val+c (factor j k)) →
    (∀ k j,B k j=(Finset.univ.filter (fun a => factor j a=k)).card) →
    ∀ j,u j (len j)/c i=(B i j:ℂ) := by
  intro hi hb hc hzero hsucc hB j
  have hn : c i ≠ 0 := by rw [hc]; exact_mod_cast hi.ne'
  apply (div_eq_iff hn).mpr
  calc
    u j (len j) = ∑ k : Fin (len j), (u j (k.val+1) - u j k.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun n => u j (n+1) - u j n),
        Finset.sum_range_sub, hzero, sub_zero]
    _ = ∑ k : Fin (len j), if factor j k = i then c i else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsucc,add_sub_cancel_left]
      by_cases h : factor j k = i
      · simp [h]
      simp [h,hc,hb _ h]
    _ = (B i j:ℂ)*c i := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hB]

open scoped Classical in
private theorem hcc0p1 : (∀ (S I:Type) [Group S] [Fintype S] [DecidableEq I]
 (n m:ℕ) (ρ:S →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
 (A:(Matrix (Fin n) (Fin n) ℂ)ˣ),
 let J:=Fin m → Fin n
 let R:=Matrix J J ℂ
 let power:Matrix (Fin n) (Fin n) ℂ → Matrix J J ℂ:=fun (H:Matrix (Fin n) (Fin n) ℂ) => (fun x y:J => ∏ a:Fin m,H (x a) (y a):R)
 let V:S → Matrix J J ℂ:=fun g => power (ρ g)
 let dual:S → Matrix J J ℂ:=fun g:S => Matrix.transpose (V g⁻¹)
 ∀ (act:(S → R) → I → I → ℕ) (i:I) (b:I → ℕ)
   (len:I → ℕ) (factor:∀ j,Fin (len j) → I)
   (c:I → ℂ) (u:I → ℕ → ℂ) (W:Option I → Type)
   [∀ j,AddCommGroup (W j)] [∀ j,Module ℂ (W j)]
   (proj:∀ j,ℕ → Module.End ℂ (W j)),
 let B:=act V
 let rank:=fun j s => Module.finrank ℂ (LinearMap.range (proj j s))
 let coeff:=fun j => u j (len j)
 0< m → (∀ g,(ρ g:Matrix (Fin n) (Fin n) ℂ).transpose*
   (A:Matrix (Fin n) (Fin n) ℂ)*(ρ g:Matrix (Fin n) (Fin n) ℂ)=A) →
 (∀ (U U':S → R) (P:Rˣ),(∀ g,(P:R)*U g=U' g*(P:R)) → act U=act U') →
 (∀ j k,Nonempty ((Fin (act V j k) → ℂ) ≃ₗ[ℂ] (Fin (act dual k j) → ℂ))) →
 0<b i → (∀ j,j≠i → b j=0) → (∀ j,c j=b j) →
 (∀ j,u j 0=0) →
 (∀ j,∀ k:Fin (len j),u j (k.val+1)=u j k.val+c (factor j k)) →
 (∀ k j,B k j=(Finset.univ.filter (fun a => factor j a=k)).card) →
 (∀ j,∃ s₀,∀ s≥s₀,proj j s*proj j s=proj j s ∧
   FiniteDimensional ℂ (LinearMap.range (proj j s)) ∧
   (rank j s:ℂ)=Option.elim j (c i) coeff) →
 c i≠0 ∧ c i=(b i:ℂ) ∧
 (∀ j,coeff j/c i=(B i j:ℂ)) ∧
 (∃ Q:Rˣ,(Q:R)=power A ∧ ∀ g,(Q:R)*V g=dual g*(Q:R)) ∧
 (∀ j k,B j k=B k j) ∧
 (∀ j,coeff j/c i=(B j i:ℂ)) ∧
 ∀ j,∃ a d:ℕ,∀ s≥a,∀ t≥d,0<rank none t ∧
   (rank (some j) s:ℂ)/(rank none t:ℂ)=coeff j/c i ∧
   (rank (some j) s:ℂ)/(rank none t:ℂ)=(B j i:ℂ)) := by
  classical
  intro S I _ _ _ n m ρ A J R power V dual act i b len factor c u W _ _ proj B rank coeff
    _ hρ hact he hb hb0 hc h0 hu hB hr
  have hn : c i ≠ 0 := by rw [hc]; exact_mod_cast hb.ne'
  have hcol : ∀ j, coeff j / c i = (B i j:ℂ) :=
    hcCount I i b len factor c u B hb hb0 hc h0 hu hB
  obtain ⟨Q,hQ,hint⟩ := hcPower S n m ρ A hρ
  have ha : B = act dual := hact V dual Q hint
  have hsym (j k : I) : B j k = B k j := by
    obtain ⟨e⟩ := he j k
    have hd := e.finrank_eq
    simp only [Module.finrank_pi,Fintype.card_fin] at hd
    exact hd.trans (congrFun (congrFun ha.symm k) j)
  have hrow (j : I) : coeff j / c i = (B j i:ℂ) := (hcol j).trans (by rw [hsym])
  refine ⟨hn,hc i,hcol,⟨Q,hQ,hint⟩,hsym,hrow,?_⟩
  intro j
  obtain ⟨a,ha⟩ := hr (some j)
  obtain ⟨d,hd⟩ := hr none
  refine ⟨a,d,?_⟩
  intro s hs t ht
  have hs' : (rank (some j) s:ℂ) = coeff j := (ha s hs).2.2
  have ht' : (rank none t:ℂ) = c i := (hd t ht).2.2
  have hnt : 0 < rank none t := Nat.pos_of_ne_zero fun h => hn (by rw [← ht',h,Nat.cast_zero])
  refine ⟨hnt,?_,?_⟩
  · rw [hs',ht']
  · rw [hs',ht',hrow]
end

theorem Conjectures.EdgePublic.HcRegularNilpotentCoefficientColumn : (by
  classical
  exact ((∀ (S L Z:Type) [Group S] [Fintype S] [AddCommGroup L] [Module ℂ L]
  [FiniteDimensional ℂ L] [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  (br:L →ₗ[ℂ] L →ₗ[ℂ] L) (A:S →* (L ≃ₗ[ℂ] L))
  (C:Z →ₗ[ℂ] Z →ₗ[ℂ] ℂ),
  let κ:=fun x y:L => LinearMap.trace ℂ L ((br x)*(br y))
  let V:=ℂ×Z×L
  let ρ:=fun (g:S) (x:V) => (x.1,x.2.1,A g x.2.2)
  let B:=fun x y:V => x.1*y.1+C x.2.1 y.2.1+κ x.2.2 y.2.2
  (∀ g x y,A g (br x y)=br (A g x) (A g y)) →
  (∀ x,(∀ y,κ x y=0) → x=0) → (∀ z,(∀ y,C z y=0) → z=0) →
  (∀ g x y,B (ρ g x) (ρ g y)=B x y) ∧
  (∀ x,(∀ y,B x y=0) → x=0) ∧
  ∃ e:V ≃ₗ[ℂ] (V →ₗ[ℂ] ℂ),(∀ x y,e x y=B x y) ∧
    ∀ g x y,e (ρ g x) y=e x (ρ g⁻¹ y)) ∧
 ∀ (S I:Type) [Group S] [Fintype S] [DecidableEq I]
 (n m:ℕ) (ρ:S →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
 (A:(Matrix (Fin n) (Fin n) ℂ)ˣ),
 let J:=Fin m → Fin n
 let R:=Matrix J J ℂ
 let power:Matrix (Fin n) (Fin n) ℂ → Matrix J J ℂ:=fun (H:Matrix (Fin n) (Fin n) ℂ) => (fun x y:J => ∏ a:Fin m,H (x a) (y a):R)
 let V:S → Matrix J J ℂ:=fun g => power (ρ g)
 let dual:S → Matrix J J ℂ:=fun g:S => Matrix.transpose (V g⁻¹)
 ∀ (act:(S → R) → I → I → ℕ) (i:I) (b:I → ℕ)
   (len:I → ℕ) (factor:∀ j,Fin (len j) → I)
   (c:I → ℂ) (u:I → ℕ → ℂ) (W:Option I → Type)
   [∀ j,AddCommGroup (W j)] [∀ j,Module ℂ (W j)]
   (proj:∀ j,ℕ → Module.End ℂ (W j)),
 let B:=act V
 let rank:=fun j s => Module.finrank ℂ (LinearMap.range (proj j s))
 let coeff:=fun j => u j (len j)
 0< m → (∀ g,(ρ g:Matrix (Fin n) (Fin n) ℂ).transpose*
   (A:Matrix (Fin n) (Fin n) ℂ)*(ρ g:Matrix (Fin n) (Fin n) ℂ)=A) →
 (∀ (U U':S → R) (P:Rˣ),(∀ g,(P:R)*U g=U' g*(P:R)) → act U=act U') →
 (∀ j k,Nonempty ((Fin (act V j k) → ℂ) ≃ₗ[ℂ] (Fin (act dual k j) → ℂ))) →
 0<b i → (∀ j,j≠i → b j=0) → (∀ j,c j=b j) →
 (∀ j,u j 0=0) →
 (∀ j,∀ k:Fin (len j),u j (k.val+1)=u j k.val+c (factor j k)) →
 (∀ k j,B k j=(Finset.univ.filter (fun a => factor j a=k)).card) →
 (∀ j,∃ s₀,∀ s≥s₀,proj j s*proj j s=proj j s ∧
   FiniteDimensional ℂ (LinearMap.range (proj j s)) ∧
   (rank j s:ℂ)=Option.elim j (c i) coeff) →
 c i≠0 ∧ c i=(b i:ℂ) ∧
 (∀ j,coeff j/c i=(B i j:ℂ)) ∧
 (∃ Q:Rˣ,(Q:R)=power A ∧ ∀ g,(Q:R)*V g=dual g*(Q:R)) ∧
 (∀ j k,B j k=B k j) ∧
 (∀ j,coeff j/c i=(B j i:ℂ)) ∧
 ∀ j,∃ a d:ℕ,∀ s≥a,∀ t≥d,0<rank none t ∧
   (rank (some j) s:ℂ)/(rank none t:ℂ)=coeff j/c i ∧
   (rank (some j) s:ℂ)/(rank none t:ℂ)=(B j i:ℂ))) := by
  exact ⟨hcc0p0, hcc0p1⟩
