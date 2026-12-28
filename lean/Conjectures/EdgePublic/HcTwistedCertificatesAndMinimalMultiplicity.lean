import Mathlib

open Polynomial Matrix in
set_option maxHeartbeats 2000000 in
private theorem shiftPoly (F : Type) [Field F] (p : ℕ) (hp : 0 < p)
    (A : Matrix (Fin p) (Fin p) F)
    (ha : ∀ i j, A i j = if i.val = (j.val+1) % p then 1 else 0) :
    A.charpoly = X^p - 1 := by
  classical
  let z : Fin p := ⟨0,hp⟩
  have col (k : ℕ) (i : Fin p) : (A^k) i z = if i.val = k % p then 1 else 0 := by
    induction k generalizing i with
    | zero => simp [Matrix.one_apply, Fin.ext_iff, z]; rfl
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single_of_mem (⟨k % p,Nat.mod_lt _ hp⟩ : Fin p) (Finset.mem_univ _)]
      · simp [ih, ha, Nat.mod_add_mod]
      · intro j _ hj
        rw [ih, ite_eq_right (fun h => hj (Fin.ext h)), mul_zero]
  have deg : A.charpoly.natDegree = p := by simp [Matrix.charpoly_natDegree_eq_dim]
  have top := A.charpoly_monic.coeff_natDegree
  rw [deg] at top
  have ch := A.aeval_self_charpoly
  rw [aeval_eq_sum_range, deg, Finset.sum_range_succ, top, one_smul] at ch
  ext k
  rcases lt_trichotomy k p with h|h|h
  · let i : Fin p := ⟨k,h⟩
    have e := congrArg (fun M : Matrix (Fin p) (Fin p) F => M i z) ch
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      col, Matrix.zero_apply] at e
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h)] at e
    · simp [i, Nat.mod_eq_of_lt h] at e
      simp [coeff_X_pow, coeff_one, h.ne, eq_neg_of_add_eq_zero_left e]
    · intro j hj hjk
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj), ite_eq_right (Ne.symm hjk), mul_zero]
  · subst k
    simp [top, coeff_one, hp.ne']
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [deg]; exact h)]
    simp [coeff_X_pow, coeff_one, Ne.symm h.ne, (hp.trans h).ne']

set_option maxHeartbeats 8000000 in
theorem Conjectures.EdgePublic.HcTwistedCertificatesAndMinimalMultiplicity : (by
  classical
  exact ((∀ (F X G : Type) [Field F] [Group G]
 (v:AddValuation F (WithTop ℝ)) (σ:F ≃+* F) (n:ℕ)
 (p:Equiv.Perm (Fin n)) (t:X ≃ X) (θ:G ≃* G)
 (ρ:G →* (Matrix (Fin n) (Fin n) F)ˣ) (w:Fin n → X → ℝ),
 (∀ a, v (σ a)=v a) → (∀ x i, w i (t x)=w (p i) x) →
 (∀ g i j, (↑(ρ (θ g)):Matrix (Fin n) (Fin n) F) i j=
   σ ((↑(ρ g):Matrix (Fin n) (Fin n) F) (p i) (p j))) →
 let norm := fun x (a:Fin n → F) => Finset.univ.inf
   (fun i => v (a i)+(w i x:WithTop ℝ))
 let J := fun x (m:ℝ) => {g:G | ∀ i j, (m:WithTop ℝ)<
   v (((↑(ρ g):Matrix (Fin n) (Fin n) F)-1) i j)+
     ((w i x-w j x:ℝ):WithTop ℝ)}
 (∀ x a, norm (t x) (fun i => σ (a (p i)))=norm x a) ∧
 (∀ x m, θ '' J x m=J (t x) m) ∧
 (∀ g x m, θ '' {h:G | g⁻¹*h*g∈J x m}=
   {h:G | (θ g)⁻¹*h*θ g∈J (t x) m}) ∧
 let N := fun (z:G × X) (a:Fin n → F) =>
   norm z.2 ((↑(ρ z.1⁻¹):Matrix (Fin n) (Fin n) F).mulVec a)
 let B := fun z:G × X => (θ z.1,t z.2)
 (∀ z a, N (B z) (fun i => σ (a (p i)))=N z a) ∧
 (∀ z z', N (B z)=N (B z') ↔ N z=N z') ∧
 ∀ g z, B (g*z.1,z.2)=(θ g*(B z).1,(B z).2)) ∧
(∀ (F G X R:Type) [Field F] [Group G]
 (v:AddValuation F (WithTop ℝ)) (σ:F ≃+* F) (θ:G ≃* G)
 (r:Equiv.Perm R) (t:X ≃ X) (a:R → X → ℝ)
 (u:R → F → G) (sgn:R → F) (B:ℝ → Subgroup G),
 (∀ z, v (σ z)=v z) → (∀ i, v (sgn i)=0) →
 (∀ i x, a (r i) (t x)=a i x) →
 (∀ i z, θ (u i z)=u (r i) (sgn i*σ z)) →
 (∀ m, θ '' (B m:Set G)=(B m:Set G)) →
 let J := fun x m => Subgroup.closure ((B m:Set G) ∪
   {g:G | ∃ i z, (m:WithTop ℝ)<v z+(a i x:WithTop ℝ) ∧ g=u i z})
 ∀ x m, θ '' (J x m:Set G)=(J (t x) m:Set G)) ∧
(∀ (G X I : Type) [Group G] [MulAction G X] [Fintype I]
 (p:Equiv.Perm I) (J:X → ℕ → Subgroup G)
 (s:X → X → ℝ),
 let T := fun x:I → X => fun i => x (p i)
 let A := fun g:I → G => fun i => g (p i)
 let act := fun (g:I → G) (x:I → X) => fun i => g i • x i
 let K := fun (x:I → X) m => {g:I → G | ∀ i, g i∈J (x i) m}
 (∀ g x, T (act g x)=act (A g) (T x)) ∧
 (∀ x m, A '' K x m=K (T x) m) ∧
 ∀ x y, (∑ i, s (T x i) (T y i))=∑ i, s (x i) (y i)) ∧
(∀ (I X E : Type) [Fintype I] [Zero E]
 (p:Equiv.Perm I) (t:X ≃ X) (T:I → E ≃ E) (w:I → X → E → ℝ),
 (∀ i a, T i a=0 ↔ a=0) →
 (∀ i x a, w i (t x) (T i a)=w (p i) x a) →
 let S := fun i x y => sSup {r:ℝ | ∃ a:E, a≠0 ∧ r=w i y a-w i x a}
 (∀ i x y, S i (t x) (t y)=S (p i) x y) ∧
 ∀ x y, (∑ i, S i (t x) (t y))=∑ i, S i x y) ∧
(∀ (F L : Type) [Field F] [Field L] [Algebra F L]
 (vF:AddValuation F (WithTop ℝ)) (vL:AddValuation L (WithTop ℝ))
 (σ:L ≃ₐ[F] L) (e:ℕ), 0<e →
 (∀ a, vL (σ a)=vL a) →
 (∀ a:F, vL (algebraMap F L a)=((e:ℝ):WithTop ℝ)*vF a) →
 (∀ a:F, vL (σ (algebraMap F L a))=((e:ℝ):WithTop ℝ)*vF a) ∧
 (∀ k:ℤ, ∃! z:ℤ × Fin e, k=(e:ℤ)*z.1+z.2.val) ∧
 ∀ (I:Type) [Fintype I] (q:I → ℚ), ∃ D:ℕ, 0<D ∧
   ∀ i, ∃ a:ℤ, (D:ℚ)*q i=a) ∧
(∀ (K H : Type) [Field K] [Group H] (n:ℕ) (G:Subgroup H) (θ:H)
 (Ad:H →* (Matrix (Fin n) (Fin n) K)ˣ),
 let C := {x:H | ∃ g:G, x=g.val*θ}
 let P := fun x:H => (Matrix.charpoly (↑(Ad x):Matrix (Fin n) (Fin n) K)).comp
   (Polynomial.X+1)
 ∃ r:ℕ, r≤n ∧ (∀ x∈C, ∀ k<r, (P x).coeff k=0) ∧
   (∃ x∈C, (P x).coeff r≠0) ∧
   (∀ g:G, ∀ x∈C, g.val⁻¹*x*g.val∈C →
     (P (g.val⁻¹*x*g.val)).coeff r=(P x).coeff r) ∧
   ∀ s:ℕ, (∀ x∈C, ∀ k<s, (P x).coeff k=0) →
     (∃ x∈C, (P x).coeff s≠0) → s=r) ∧
(∀ (K:Type) [Field K] (n r:ℕ),
 ∃ P:MvPolynomial (Fin n × Fin n) K, ∀ A:Matrix (Fin n) (Fin n) K,
 MvPolynomial.eval (fun ij => A ij.1 ij.2) P=
   (A.charpoly.comp (Polynomial.X+1)).coeff r) ∧
(∀ (F : Type) [Field F] (p:ℕ) [Fact p.Prime] [CharP F p],
 let A : Matrix (Fin p) (Fin p) F := fun i j =>
   if i.val=(j.val+1) % p then 1 else 0
 (A.charpoly.comp (Polynomial.X+1))=Polynomial.X^p) ∧
(∀ (F:Type) [Field F] [CharZero F] (p:ℕ), 0<p →
 let A:Matrix (Fin p) (Fin p) F := fun i j =>
   if i.val=(j.val+1) % p then 1 else 0
 let P := A.charpoly.comp (Polynomial.X+1)
 P.coeff 0=0 ∧ P.coeff 1=(p:F) ∧ P.coeff 1≠0) ∧
(∀ (G F : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
 [MeasurableSpace G] [BorelSpace G] [NontriviallyNormedField F]
 (μ:MeasureTheory.Measure G) [μ.IsHaarMeasure]
 (q:ℝ) (Δ:G → F) (J:ℕ → Subgroup G)
 (T:ℕ → G → ℂ) (τ:LocallyConstant G ℂ →ₗ[ℂ] ℂ), 1<q →
 let Spec := fun f:G → ℂ =>
 (∀ K:Set G, IsCompact K → MeasureTheory.IntegrableOn f K μ) ∧
 (∀ x, Δ x=0 → f x=0) ∧
 (∀ x, Δ x≠0 → ∃ O:Set G, IsOpen O ∧ x∈O ∧ ∀ y∈O, f y=f x) ∧
 (∀ φ:LocallyConstant G ℂ, HasCompactSupport (φ:G → ℂ) →
   τ φ=∫ x, φ x*f x ∂μ) ∧
 ∀ K:Set G, IsCompact K → ∃ (b c:ℕ) (ε C:ℝ),
 0<b ∧ 0<c ∧ 0<ε ∧ 0<C ∧
 MeasureTheory.IntegrableOn (fun x => ‖f x‖^(1+ε)) K μ ∧
 (∀ (n H:ℕ) x, x∈K → q^(-(n:ℝ))≤‖Δ x‖ →
   (b*(n+1)≤H → T H x=f x) ∧ ‖T H x‖≤C*q^(c*(n+1):ℝ)) ∧
 (∀ n:ℕ, ∀ x∈K, q^(-(n:ℝ))≤‖Δ x‖ →
   ∀ u∈J (c*(n+1)), f (x*u)=f x) ∧
 (∀ H:ℕ, MeasureTheory.IntegrableOn (fun x => ‖T H x-f x‖^(1+ε)) K μ ∧
   (∫ x in K, ‖T H x-f x‖^(1+ε) ∂μ)≤C*q^(-ε*(H:ℝ)/b))
 ∀ f, Spec f → (∀ g, Spec g → g=f) ∧
   ∀ x, Δ x≠0 → ∃ h, ∀ H≥h, T H x=f x))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F X G _ _ v σ n p t θ ρ w hv hw hr norm J
    let U := fun a : Fin n → F => fun i => σ (a (p i))
    have hn (x : X) (a : Fin n → F) : norm (t x) (U a) = norm x a := by
      simp only [norm, U, hv, hw]
      apply le_antisymm <;> apply Finset.le_inf <;> intro i _
      · apply le_trans (Finset.inf_le (Finset.mem_univ (p.symm i)))
        simp
      · exact Finset.inf_le (Finset.mem_univ (p i))
    have hj (x : X) (m : ℝ) (g : G) : θ g ∈ J (t x) m ↔ g ∈ J x m := by
      have he (i j : Fin n) :
          ((↑(ρ (θ g)) : Matrix (Fin n) (Fin n) F) - 1) i j =
          σ (((↑(ρ g) : Matrix (Fin n) (Fin n) F) - 1) (p i) (p j)) := by
        simp [Matrix.one_apply, hr, apply_ite σ]
      simp only [J, Set.mem_ofPred_eq, he, hv, hw]
      exact ⟨fun h i j => by simpa using h (p.symm i) (p.symm j), fun h i j => h _ _⟩
    refine ⟨hn, ?_, ?_, ?_⟩
    · intro x m
      ext y
      obtain ⟨g,rfl⟩ := θ.surjective y
      simp [Set.mem_image, θ.injective.eq_iff, hj]
    · intro g x m
      ext y
      obtain ⟨h,rfl⟩ := θ.surjective y
      simp only [Set.mem_image, θ.injective.eq_iff, exists_eq_right]
      simp only [Set.mem_ofPred_eq, ← map_inv, ← map_mul, hj]
    intro N B
    have hN (z : G × X) (a : Fin n → F) : N (B z) (U a) = N z a := by
      unfold N
      rw [← hn z.2]
      change norm (t z.2) _ = norm (t z.2) _
      congr 1
      funext i
      simp only [B, ← map_inv, Matrix.mulVec, dotProduct, U, hr, map_sum, map_mul]
      exact Equiv.sum_comp p (fun j => σ ((↑(ρ z.1⁻¹) : Matrix (Fin n) (Fin n) F) (p i) j) * σ (a j))
    refine ⟨hN, ?_, fun g z => by simp [B]⟩
    intro z z'
    constructor
    · intro h
      funext a
      rw [← hN, ← hN z', h]
    · intro h
      funext a
      have ha : U (fun i => σ.symm (a (p.symm i))) = a := by ext; simp [U]
      let b := fun i => σ.symm (a (p.symm i))
      exact (congrArg (N (B z)) ha.symm).trans ((hN z b).trans
        ((congrFun h b).trans ((hN z' b).symm.trans (congrArg (N (B z')) ha))))
  · intro F G X R _ _ v σ θ r t a u s B hv hs ha hu hb J x m
    change (Subgroup.map θ.toMonoidHom (J x m) : Set G) = _
    unfold J
    rw [MonoidHom.map_closure]
    have he : ⇑θ.toMonoidHom = θ := rfl
    rw [he, Set.image_union, hb]
    suffices θ '' {g : G | ∃ i z, (m : WithTop ℝ) < v z + (a i x : WithTop ℝ) ∧ g = u i z} =
        {g : G | ∃ i z, (m : WithTop ℝ) < v z + (a i (t x) : WithTop ℝ) ∧ g = u i z} by rw [this]
    ext g
    constructor
    · rintro ⟨_, ⟨i,z,h,rfl⟩, rfl⟩
      exact ⟨r i, s i * σ z, by simpa [map_mul, hs, hv, ha] using h, hu i z⟩
    · rintro ⟨j,y,h,rfl⟩
      obtain ⟨i,rfl⟩ := r.surjective j
      have nz : s i ≠ 0 := by
        intro e
        simpa [e] using hs i
      obtain ⟨z,hz⟩ := σ.surjective (y / s i)
      have hy : s i * σ z = y := by rw [hz, mul_div_cancel₀ _ nz]
      rw [← hy] at h
      exact ⟨u i z, ⟨i,z,by simpa [map_mul, hs, hv, ha] using h,rfl⟩, by rw [hu, hy]⟩
  · intro G X I _ _ _ p J s T A act K
    refine ⟨fun _ _ => rfl, ?_, fun x y => Equiv.sum_comp p (fun i => s (x i) (y i))⟩
    intro x m
    ext g
    constructor
    · rintro ⟨h,hh,rfl⟩
      exact fun i => hh (p i)
    · intro h
      exact ⟨fun i => g (p.symm i), fun i => by simpa [T] using h (p.symm i),
        by funext i; simp [A]⟩
  · intro I X E _ _ p t T w hz hw S
    have he (i : I) (x y : X) : S i (t x) (t y) = S (p i) x y := by
      unfold S
      congr 1
      ext z
      constructor
      · rintro ⟨b,h,rfl⟩
        obtain ⟨a,rfl⟩ := (T i).surjective b
        exact ⟨a, mt (hz i a).mpr h, by rw [hw,hw]⟩
      · rintro ⟨a,h,rfl⟩
        exact ⟨T i a, mt (hz i a).mp h, by rw [hw,hw]⟩
    exact ⟨he, fun x y => by simp_rw [he]; exact Equiv.sum_comp p (fun i => S i x y)⟩
  · intro F L _ _ _ vF vL σ e he hv hmap
    refine ⟨fun a => (hv _).trans (hmap _), ?_, ?_⟩
    · intro k
      have pos : (0:ℤ) < e := by exact_mod_cast he
      have lo := Int.emod_nonneg k pos.ne'
      have hi := Int.emod_lt_of_pos k pos
      refine ⟨(k / e, ⟨(k % e).toNat, by omega⟩), ?_, ?_⟩
      · simp only [Int.toNat_of_nonneg lo]
        exact (Int.mul_ediv_add_emod k e).symm
      · rintro ⟨q,r⟩ h
        change k = (e:ℤ)*q + r.val at h
        have hr : (r.val:ℤ) < e := by exact_mod_cast r.isLt
        have rem : k % e = r.val := by
          rw [h, add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hr]
        apply Prod.ext
        · change q = k / (e:ℤ)
          apply mul_left_cancel₀ pos.ne'
          have := Int.mul_ediv_add_emod k e
          omega
        · apply Fin.ext
          simp [rem]
    · intro I _ q
      let D := ∏ i, (q i).den
      refine ⟨D, Finset.prod_pos (fun i _ => (q i).den_pos), fun i => ?_⟩
      obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
      refine ⟨(d:ℤ)*(q i).num, ?_⟩
      unfold D
      rw [hd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num]
      ring
  · intro K H _ _ n G θ Ad C P
    have deg (x : H) : (P x).natDegree = n := by
      simp [P, Polynomial.natDegree_comp, Matrix.charpoly_natDegree_eq_dim]
    have nz (x : H) : P x ≠ 0 := by
      have hm : (Polynomial.X + 1 : Polynomial K).Monic := by
        simpa using (Polynomial.monic_X_add_C (1:K))
      unfold P
      exact ((Matrix.charpoly_monic _).comp hm (by simp)).ne_zero
    have ex : ∃ k, ∃ x ∈ C, (P x).coeff k ≠ 0 := by
      refine ⟨n,θ,⟨1,by simp⟩,?_⟩
      rw [← deg θ]
      exact Polynomial.leadingCoeff_ne_zero.mpr (nz θ)
    let r := Nat.find ex
    have low (x : H) (hx : x ∈ C) (k : ℕ) (hk : k < r) : (P x).coeff k = 0 := by
      by_contra h
      exact (Nat.find_min ex hk) ⟨x,hx,h⟩
    obtain ⟨y,hy,hny⟩ := Nat.find_spec ex
    refine ⟨r, ?_, low, ⟨y,hy,hny⟩, ?_, ?_⟩
    · by_contra! h
      exact hny (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [deg]; exact h))
    · intro g x _ _
      unfold P
      rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm,
        ← mul_assoc, Units.mul_inv, one_mul]
    · rintro s hs ⟨x,hx,h⟩
      exact le_antisymm (le_of_not_gt (fun he => hny (hs y hy r he))) (Nat.find_min' ex ⟨x,hx,h⟩)
  · intro K _ n r
    let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
      Matrix.of fun i j => MvPolynomial.X (i,j)
    refine ⟨(M.charpoly.comp (Polynomial.X+1)).coeff r, ?_⟩
    intro A
    let f := MvPolynomial.eval (fun ij : Fin n × Fin n => A ij.1 ij.2)
    have he : M.map f = A := by ext; simp [M,f]
    change f _ = _
    rw [← Polynomial.coeff_map, Polynomial.map_comp, ← Matrix.charpoly_map, he]
    simp
  · intro F _ p hp _ A
    rw [shiftPoly F p hp.out.pos A (fun _ _ => rfl)]
    simp [Polynomial.sub_comp, Polynomial.pow_comp, add_pow_char]
  · intro F _ _ p hp A P
    unfold P
    rw [shiftPoly F p hp A (fun _ _ => rfl)]
    simp [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_one, hp.ne']
  · intro G F _ _ _ _ _ _ _ _ _ μ _ q Δ J T τ hq Spec f hf
    have stable (g : G → ℂ) (hg : Spec g) (x : G) (hx : Δ x ≠ 0) :
        ∃ h, ∀ H ≥ h, T H x = g x := by
      obtain ⟨b,c,ε,C,_,_,_,_,_,ht,_⟩ := hg.2.2.2.2 {x} isCompact_singleton
      obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) (inv_lt_one_of_one_lt₀ hq)
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith : 0 ≤ q)] at hn
      exact ⟨b*(n+1), fun H hH => (ht n H x rfl hn.le).1 hH⟩
    refine ⟨?_, stable f hf⟩
    intro g hg
    funext x
    by_cases h : Δ x = 0
    · rw [hg.2.1 x h, hf.2.1 x h]
    obtain ⟨a,ha⟩ := stable f hf x h
    obtain ⟨b,hb⟩ := stable g hg x h
    exact (hb (max a b) (le_max_right _ _)).symm.trans (ha _ (le_max_left _ _))
