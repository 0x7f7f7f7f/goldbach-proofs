import Mathlib

namespace Symplectic123

theorem partTwo : (∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F] (h z:ℕ),
 let H:=(Fin h ⊕ Fin h) → F
 let Z:=Fin z → F
 let E:=H×Z
 ∀ (B:E →ₗ[F] E →ₗ[F] F) (A:E →ₗ[F] E),
 (∀ x,(∀ y,B x y=0) → x=0) →
 (∀ x:H,∀ y:E,B (A (x,0)) y=∑ i:Fin h,
   (x (Sum.inl i)*y.1 (Sum.inr i)-x (Sum.inr i)*y.1 (Sum.inl i))) →
 ∃ dual:E ≃ₗ[F] E,(∀ x:H,dual (x,0)=A (x,0)) ∧
 {v:E | ∀ u:E,‖u‖≤1 → ‖B v u‖≤1}=dual '' {u:E | ‖u‖≤1}) := by
  classical
  intro F _ _ h z H Z E B A hB hA
  let P : E →ₗ[F] E →ₗ[F] F := LinearMap.mk₂ F
    (fun x y : E =>
      ((∑ i : Fin h, x.1 (Sum.inl i) * y.1 (Sum.inr i)) -
       (∑ i : Fin h, x.1 (Sum.inr i) * y.1 (Sum.inl i))) + ∑ i : Fin z, x.2 i * y.2 i)
    (by intro x x' y; simp only [E,H,Z,Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]; ring)
    (by intro c x y; simp only [E,H,Z,Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, mul_add, mul_sub, Finset.mul_sum, mul_assoc])
    (by intro x y y'; simp only [E,H,Z,Prod.fst_add, Prod.snd_add, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]; ring)
    (by intro c x y; simp only [E,H,Z,Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, mul_add, mul_sub, Finset.mul_sum, mul_left_comm])
  have he (x y : E) : P x y =
      ((∑ i : Fin h, x.1 (Sum.inl i) * y.1 (Sum.inr i)) -
       (∑ i : Fin h, x.1 (Sum.inr i) * y.1 (Sum.inl i))) + ∑ i : Fin z, x.2 i * y.2 i := rfl
  have hl (x : E) (i : Fin h) : P x (Pi.single (Sum.inr i) 1,0) = x.1 (Sum.inl i) := by
    simp [he,H,Z,Pi.single_apply]
  have hr (x : E) (i : Fin h) : P x (Pi.single (Sum.inl i) 1,0) = -x.1 (Sum.inr i) := by
    simp [he,H,Z,Pi.single_apply]
  have hz (x : E) (i : Fin z) : P x (0,Pi.single i 1) = x.2 i := by
    simp [he,H,Z,Pi.single_apply]
  have hinj : Function.Injective P := by
    intro x y hxy
    apply Prod.ext
    · funext i
      cases i with
      | inl i => rw [← hl, hxy, hl]
      | inr i => apply neg_injective; rw [← hr,hxy,hr]
    · funext i
      rw [← hz,hxy,hz]
  have hbi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact hB x fun y => by rw [hx]; rfl
  have hdim : Module.finrank F E = Module.finrank F (E →ₗ[F] F) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  let e := LinearEquiv.ofInjectiveOfFinrankEq P hinj hdim
  let f := LinearEquiv.ofInjectiveOfFinrankEq B hbi hdim
  let dual := e.trans f.symm
  have hdual (x : E) : B (dual x) = P x := f.apply_symm_apply (e x)
  have hsingle {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
      ‖(Pi.single i (1 : F) : ι → F)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    rw [Pi.single_apply]
    split <;> simp
  have hsum {ι : Type} [Fintype ι] (g : ι → F) (hg : ∀ i, ‖g i‖ ≤ 1) :
      ‖∑ i, g i‖ ≤ 1 := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg i) ih)
  have hprod {u v : F} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u*v‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans hu
  refine ⟨dual, ?_, ?_⟩
  · intro x
    apply hbi
    rw [hdual]
    apply LinearMap.ext
    intro y
    simp [hA, he, Z, Finset.sum_sub_distrib]
  · ext v
    constructor
    · intro hv
      obtain ⟨x,rfl⟩ := dual.surjective v
      have ht (u : E) (hu : ‖u‖ ≤ 1) : ‖P x u‖ ≤ 1 := by rw [← hdual]; exact hv u hu
      refine ⟨x, ?_, rfl⟩
      change ‖x‖ ≤ 1
      rw [Prod.norm_def, max_le_iff]
      constructor
      · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro i
        cases i with
        | inl i =>
          rw [← hl]
          exact ht _ (by rw [Prod.norm_def]; exact max_le (hsingle _) (by simp))
        | inr i =>
          rw [← norm_neg, ← hr]
          exact ht _ (by rw [Prod.norm_def]; exact max_le (hsingle _) (by simp))
      · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro i
        rw [← hz]
        exact ht _ (by rw [Prod.norm_def]; exact max_le (by simp) (hsingle _))
    · rintro ⟨x,hx,rfl⟩ u hu
      change ‖x‖ ≤ 1 at hx
      rw [Prod.norm_def, max_le_iff] at hx hu
      have hx1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx.1
      have hx2 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hx.2
      have hu1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hu.1
      have hu2 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hu.2
      rw [hdual, he, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact hsum _ fun i => hprod (hx1 _) (hu1 _)
        · rw [norm_neg]; exact hsum _ fun i => hprod (hx1 _) (hu1 _)
      · exact hsum _ fun i => hprod (hx2 _) (hu2 _)

theorem partThree : (∀ (F G:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 [Group G] (n C D:ℕ) (q:ℝ) (π:F)
 (γ:(Fin n → F) → G) (mul:(Fin n → F) → (Fin n → F) → (Fin n → F))
 (inv:(Fin n → F) → (Fin n → F)) (ell:(Fin n → F) →L[F] F)
 (ψ:F →+ Additive ℂˣ),
 let ball:=fun j:ℕ => {x:Fin n → F | ‖x‖≤q^(-(j:ℝ))}
 1<q → π≠0 → ‖π‖=q⁻¹ → γ 0=1 →
 Set.InjOn γ {x | ‖x‖≤1} →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → γ (mul x y)=γ x*γ y) →
 (∀ x,‖x‖≤1 → γ (inv x)=(γ x)⁻¹) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → ‖mul x y-x-y‖≤q^C*‖x‖*‖y‖) →
 (∀ x,‖x‖≤1 → ‖inv x+x‖≤q^C*‖x‖^2) →
 (∀ x,‖ell x‖≤q^D*‖x‖) → (∀ t:F,‖t‖≤1 → ψ t=0) →
 (∃ j₀:ℕ,∀ j:ℕ,j₀≤j → ∃ K:Subgroup G,(K:Set G)=γ '' ball j) ∧
 ∀ s c:ℕ,C+D≤c → C≤ s →
 ∃ V:Subgroup G,∃ χ:V →* ℂˣ,(V:Set G)=γ '' ball (s+c) ∧
 ∀ x∈ball (s+c),∀ v:V,v.val=γ x →
   χ v=Additive.toMul (ψ (π^(-((2*s:ℕ):ℤ))*ell x))) := by
  classical
  intro F G _ _ _ n C D q π γ mul inv ell ψ ball hq hπ hnorm hzero hinj
    hmul hinv herr herr' hell hψ
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let r := fun j : ℕ => (q ^ j)⁻¹
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hb (j : ℕ) (x) : x ∈ ball j ↔ ‖x‖ ≤ r j := by
    simp [ball, r, Real.rpow_neg hq0.le]
  have hb0 (j : ℕ) : 0 ∈ ball j := by
    rw [hb, norm_zero]
    exact (hr j).le
  have hle {j : ℕ} {x} (hx : x ∈ ball j) : ‖x‖ ≤ 1 := by
    apply ((hb j x).mp hx).trans
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)
  have hsmall (j : ℕ) (hj : C ≤ j) : q^C * r j * r j ≤ r j := by
    apply mul_le_of_le_one_left (hr j).le
    rw [show r j = (q^j)⁻¹ from rfl, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hq.le hj)
  have he {j : ℕ} {x y} (hx : x ∈ ball j) (hy : y ∈ ball j) :
      ‖mul x y - x - y‖ ≤ q^C * r j * r j := by
    refine (herr x y (hle hx) (hle hy)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hb j x).mp hx) (by positivity))
      ((hb j y).mp hy) (norm_nonneg _) (mul_nonneg (by positivity) (hr j).le)
  have hclosed {j : ℕ} (hj : C ≤ j) {x y} (hx : x ∈ ball j) (hy : y ∈ ball j) :
      mul x y ∈ ball j := by
    apply (hb j _).mpr
    rw [show mul x y = (mul x y - x - y) + (x + y) by abel]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((he hx hy).trans (hsmall j hj)) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hb j x).mp hx) ((hb j y).mp hy))
  have hiclosed {j : ℕ} (hj : C ≤ j) {x} (hx : x ∈ ball j) : inv x ∈ ball j := by
    apply (hb j _).mpr
    have hx' := (hb j x).mp hx
    have h1 : ‖inv x + x‖ ≤ r j := by
      refine (herr' x (hle hx)).trans (le_trans ?_ (hsmall j hj))
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) hx') (by positivity)
    rw [show inv x = (inv x + x) + -x by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by simpa using hx'))
  let K (j : ℕ) (hj : C ≤ j) : Subgroup G :=
    { carrier := γ '' ball j
      one_mem' := ⟨0, hb0 j, hzero⟩
      mul_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        exact ⟨mul x y,hclosed hj hx hy,hmul x y (hle hx) (hle hy)⟩
      inv_mem' := by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨inv x,hiclosed hj hx,hinv x (hle hx)⟩ }
  refine ⟨⟨C, fun j hj => ⟨K j hj,rfl⟩⟩, ?_⟩
  intro s c hc hs
  let j := s+c
  have hj : C ≤ j := hs.trans (Nat.le_add_right _ _)
  let V := K j hj
  let α := π^(-((2*s:ℕ):ℤ))
  have hα : ‖α‖ = q^(2*s) := by
    unfold α
    rw [norm_zpow, hnorm, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  have hval : q^(2*s) * (q^D * (q^C * r j * r j)) ≤ 1 := by
    calc
      _ = q^(2*s+D+C) * (q^(j+j))⁻¹ := by
        rw [pow_add, pow_add, pow_add]
        unfold r
        rw [mul_inv]
        ring
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact pow_le_pow_right₀ hq.le (by unfold j; omega)
  have hmap {x y} (hx : x ∈ ball j) (hy : y ∈ ball j) :
      ψ (α * ell (mul x y)) = ψ (α * ell x) + ψ (α * ell y) := by
    have hbound : ‖α * ell (mul x y - x - y)‖ ≤ 1 := by
      rw [norm_mul, hα]
      refine le_trans ?_ hval
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hell _).trans (mul_le_mul_of_nonneg_left (he hx hy) (by positivity))
    have hz := hψ _ hbound
    rw [map_sub, map_sub, mul_sub, mul_sub, map_sub, map_sub, sub_sub, sub_eq_zero] at hz
    exact hz
  have hlift (v : V) : ∃ x ∈ ball j, γ x = v.val := v.property
  choose lift hl hγ using hlift
  let χ := fun v : V => Additive.toMul (ψ (α * ell (lift v)))
  have hχ (x) (hx : x ∈ ball j) (v : V) (hv : v.val = γ x) :
      χ v = Additive.toMul (ψ (α * ell x)) := by
    have hu : lift v = x := hinj (hle (hl v)) (hle hx) ((hγ v).trans hv)
    unfold χ
    rw [hu]
  have hone : χ 1 = 1 := by
    rw [hχ 0 (hb0 j) 1 hzero.symm, map_zero, mul_zero, map_zero]
    rfl
  have hmul' (v w : V) : χ (v*w) = χ v * χ w := by
    have hγ' : (v*w).val = γ (mul (lift v) (lift w)) := by
      rw [hmul _ _ (hle (hl v)) (hle (hl w)), hγ, hγ]
      rfl
    rw [hχ _ (hclosed hj (hl v) (hl w)) (v*w) hγ', hmap (hl v) (hl w)]
    rfl
  exact ⟨V, { toFun := χ, map_one' := hone, map_mul' := hmul' }, rfl, hχ⟩

end Symplectic123

namespace Symplectic123

theorem symplecticCoordinates {F : Type} [Field F] (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (ω : V →ₗ[F] V →ₗ[F] F), Module.finrank F V ≤ n →
      (∀ x, ω x x = 0) → (∀ x, (∀ y, ω x y = 0) → x = 0) →
      ∃ h : ℕ, ∃ c : V ≃ₗ[F] (Fin h ⊕ Fin h → F),
        ∀ x y, ω x y = ∑ i : Fin h,
          (c x (.inl i) * c y (.inr i) - c x (.inr i) * c y (.inl i)) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ ω hdim halt hnd
    rcases subsingleton_or_nontrivial V with hs | hn
    · refine ⟨0, LinearEquiv.ofSubsingleton _ _, ?_⟩
      intro x y
      rw [Subsingleton.elim x y, halt]
      simp
    obtain ⟨p,hp⟩ := exists_ne (0 : V)
    obtain ⟨q', hq'⟩ : ∃ q, ω p q ≠ 0 := by
      by_contra! h
      exact hp (hnd p h)
    let q := (ω p q')⁻¹ • q'
    have hpq : ω p q = 1 := by
      unfold q
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hq']
    have hsk (x y : V) : ω x y = -ω y x := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] using halt (y+x)
    let α := ω.flip q
    let β := ω p
    have hap : α p = 1 := hpq
    have haq : α q = 0 := halt q
    have hbp : β p = 0 := halt p
    have hbq : β q = 1 := hpq
    let U := LinearMap.ker α ⊓ LinearMap.ker β
    have hu (z : U) : α z = 0 ∧ β z = 0 := z.property
    have hlt : Module.finrank F U < n := by
      apply lt_of_lt_of_le _ hdim
      apply Submodule.finrank_lt
      intro htop
      have hmem : p ∈ U := htop.symm ▸ Submodule.mem_top
      exact one_ne_zero (hap.symm.trans (hu ⟨p,hmem⟩).1)
    let r : V →ₗ[F] V := LinearMap.id - α.smulRight p - β.smulRight q
    have hr (x : V) : r x = x - α x • p - β x • q := rfl
    have hrU (x : V) : r x ∈ U := by
      change α (r x) = 0 ∧ β (r x) = 0
      simp [hr, hap, haq, hbp, hbq]
    let R := r.codRestrict U hrU
    have hrp : R p = 0 := Subtype.ext (show r p = 0 by simp [hr, hap, hbp])
    have hrq : R q = 0 := Subtype.ext (show r q = 0 by simp [hr, haq, hbq])
    have hru (z : U) : R z = z := Subtype.ext (show r z = z.val by simp [hr, hu z])
    let Ω := ω.domRestrict₁₂ U U
    have hform (x y : V) : ω x y = α x * β y - β x * α y + Ω (R x) (R y) := by
      change ω x y = α x * β y - β x * α y + ω (r x) (r y)
      have h1 (v : V) : ω v q = α v := rfl
      have h2 (v : V) : ω p v = β v := rfl
      have h3 (v : V) : ω q v = -α v := hsk q v
      have h4 (v : V) : ω v p = -β v := hsk v p
      simp only [hr, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        halt, hpq, h1, h2, h3, h4, hap]
      ring
    have hndU (x : U) (hx : ∀ y, Ω x y = 0) : x = 0 := by
      apply Subtype.ext
      apply hnd x.val
      intro y
      rw [hform, (hu x).1, (hu x).2, hru, hx]
      ring
    obtain ⟨h,c,hc⟩ := ih _ hlt U Ω le_rfl (fun x => halt x) hndU
    let tail (i : Fin h ⊕ Fin h) : V →ₗ[F] F :=
      (LinearMap.proj i).comp (c.toLinearMap.comp R)
    let C : V →ₗ[F] (Fin (h+1) ⊕ Fin (h+1) → F) :=
      LinearMap.pi (Sum.elim (Fin.cons α (fun i => tail (.inl i)))
        (Fin.cons β (fun i => tail (.inr i))))
    have hL (x : V) : C x (.inl 0) = α x := by simp [C]
    have hR (x : V) : C x (.inr 0) = β x := by simp [C]
    have hLs (x : V) (i : Fin h) : C x (.inl i.succ) = c (R x) (.inl i) := by
      simp [C, tail]
    have hRs (x : V) (i : Fin h) : C x (.inr i.succ) = c (R x) (.inr i) := by
      simp [C, tail]
    have hC (x y : V) : ω x y = ∑ i : Fin (h+1),
        (C x (.inl i) * C y (.inr i) - C x (.inr i) * C y (.inl i)) := by
      rw [Fin.sum_univ_succ, hform, hc]
      simp only [hL, hR, hLs, hRs]
    have hinj : Function.Injective C := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply hnd
      intro z
      simp [hC, hxy]
    have hsur : Function.Surjective C := by
      intro v
      let z := c.symm (fun i => v (Sum.map Fin.succ Fin.succ i))
      let x := v (.inl 0) • p + v (.inr 0) • q + z.val
      have hrx : R x = z := by simp [x, hrp, hrq, hru]
      refine ⟨x, ?_⟩
      funext i
      rcases i with i | i
      · cases i using Fin.cases with
        | zero => rw [hL]; simp [x, hap, haq, hu z]
        | succ i => rw [hLs, hrx]; simp [z]
      · cases i using Fin.cases with
        | zero => rw [hR]; simp [x, hbp, hbq, hu z]
        | succ i => rw [hRs, hrx]; simp [z]
    exact ⟨h+1, LinearEquiv.ofBijective C ⟨hinj, hsur⟩, hC⟩

theorem partOne : (∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 [AddCommGroup E] [Module F E] [FiniteDimensional F E]
 (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F) (e:E)
 (H:Submodule F E),
 (∀ x,br x x=0) → (∀ x y,B x y=B y x) →
 (∀ x,(∀ y,B x y=0) → x=0) →
 (∀ a x y,B (br a x) y+B x (br a y)=0) →
 IsCompl H (LinearMap.ker ((br.flip) e)) →
 ∃ h:ℕ,∃ b:Module.Basis (Fin h ⊕ Fin h) F H,
 (∀ x y:H,B e (br x.val y.val)=
   ∑ i:Fin h,(b.repr x (Sum.inl i)*b.repr y (Sum.inr i)-
     b.repr x (Sum.inr i)*b.repr y (Sum.inl i))) ∧
 ∀ x:H,((∀ u:H,(∀ i,‖b.repr u i‖≤1) → ‖B e (br x.val u.val)‖≤1) ↔
   ∀ i,‖b.repr x i‖≤1)) := by
  classical
  intro F E _ _ _ _ _ br B e H halt _hsym hB hinv hcompl
  have hsk (x y : E) : br x y = -br y x := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] using halt (y+x)
  let ω := (br.compr₂ (B e)).domRestrict₁₂ H H
  have hwalt (x : H) : ω x x = 0 := by
    change B e (br x.val x.val) = 0
    rw [halt, map_zero]
  have hwnd (x : H) (hx : ∀ y, ω x y = 0) : x = 0 := by
    have hzero (y : E) : B e (br x.val y) = 0 := by
      obtain ⟨u, v, hu, hv, rfl⟩ :=
        Submodule.codisjoint_iff_exists_add_eq.mp hcompl.codisjoint y
      have h1 : B e (br x.val u) = 0 := hx ⟨u,hu⟩
      have h2 := hinv v e x.val
      change br v e = 0 at hv
      rw [hv, map_zero, LinearMap.zero_apply, zero_add] at h2
      rw [map_add, map_add, h1, zero_add, hsk x.val v, map_neg, h2, neg_zero]
    have hker : x.val ∈ LinearMap.ker (br.flip e) := by
      change br x.val e = 0
      apply hB
      intro y
      simpa only [hzero, add_zero] using hinv x.val e y
    exact Subtype.ext (Submodule.disjoint_def.mp hcompl.disjoint x.val x.property hker)
  obtain ⟨h,c,hc⟩ := symplecticCoordinates _ H ω le_rfl hwalt hwnd
  let b := (Pi.basisFun F (Fin h ⊕ Fin h)).map c.symm
  have hcoord (x : H) (i : Fin h ⊕ Fin h) : b.repr x i = c x i := by
    simp [b, Pi.basisFun_repr]
  have hform (x y : H) : B e (br x.val y.val) =
      ∑ i : Fin h, (b.repr x (.inl i) * b.repr y (.inr i) -
        b.repr x (.inr i) * b.repr y (.inl i)) := by
    simp only [hcoord]
    exact hc x y
  refine ⟨h, b, hform, ?_⟩
  intro x
  constructor
  · intro hx
    have htest (j : Fin h ⊕ Fin h) :
        ‖B e (br x.val (b j).val)‖ ≤ 1 := by
      apply hx (b j)
      intro i
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split <;> simp
    rintro (i|i)
    · have hi := htest (.inr i)
      rw [hform] at hi
      simpa [Module.Basis.repr_self, Finsupp.single_apply] using hi
    · have hi := htest (.inl i)
      rw [hform] at hi
      simpa [Module.Basis.repr_self, Finsupp.single_apply] using hi
  · intro hx u hu
    rw [hform]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, norm_mul, norm_mul]
    exact max_le ((mul_le_of_le_one_right (norm_nonneg _) (hu _)).trans (hx _))
      ((mul_le_of_le_one_right (norm_nonneg _) (hu _)).trans (hx _))

end Symplectic123

namespace Symplectic123

open MeasureTheory

theorem twistedProjection {K V : Type} [Group K] [Fintype K] [AddCommGroup V] [Module ℂ V]
    (ρ : K →* (V ≃ₗ[ℂ] V)) (χ : K →* ℂˣ) :
    LinearMap.IsProj (Submodule.span ℂ {v : V | ∀ k : K, ρ k v = (χ k : ℂ) • v})
      ((Fintype.card K : ℂ)⁻¹ • ∑ k : K, (χ k : ℂ)⁻¹ • (ρ k).toLinearMap) := by
  classical
  let P : Module.End ℂ V :=
    (Fintype.card K : ℂ)⁻¹ • ∑ k : K, (χ k : ℂ)⁻¹ • (ρ k).toLinearMap
  have hp (v : V) : P v = (Fintype.card K : ℂ)⁻¹ • ∑ k : K, (χ k : ℂ)⁻¹ • ρ k v := by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]
  have hcard : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro v
    apply Submodule.subset_span
    intro g
    change ρ g (P v) = (χ g : ℂ) • P v
    rw [hp, map_smul, map_sum, smul_comm (χ g : ℂ), Finset.smul_sum (r := (χ g : ℂ))]
    apply congrArg ((Fintype.card K : ℂ)⁻¹ • ·)
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_
    change ρ g ((χ k : ℂ)⁻¹ • ρ k v) = (χ g : ℂ) • ((χ (g*k) : ℂ)⁻¹ • ρ (g*k) v)
    rw [map_smul, map_mul, map_mul, Units.val_mul, smul_smul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (χ g).ne_zero, one_mul]
    rfl
  · intro v hv
    change P v = v
    induction hv using Submodule.span_induction with
    | mem v hv =>
      have hv' : ∀ k : K, ρ k v = (χ k : ℂ) • v := hv
      have h (k : K) : (χ k : ℂ)⁻¹ • ρ k v = v := by
        rw [hv', inv_smul_smul₀ (χ k).ne_zero]
      rw [hp]
      simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
        inv_smul_smul₀ hcard]
    | zero => exact map_zero P
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul t x _ hx => rw [map_smul, hx]

theorem uniformFibers {G K : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [Group K] [Fintype K] [TopologicalSpace K] [DiscreteTopology K]
    (η : Measure G) [η.IsHaarMeasure] (κ : G →* K)
    (hκ : Continuous κ) (hs : Function.Surjective κ) (hη : η Set.univ = 1) :
    ∀ k : K, (η {g : G | κ g = k}).toReal = (Fintype.card K : ℝ)⁻¹ := by
  classical
  let A := fun k : K => {g : G | κ g = k}
  have hm (k : K) : MeasurableSet (A k) := ((isOpen_discrete {k}).preimage hκ).measurableSet
  have hd : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy =>
      hij ((show κ x = i from hx).symm.trans (show κ x = j from hy))
  have hu : ⋃ k, A k = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨κ x, rfl⟩
  have hfin (k : K) : η (A k) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [hη]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ _))
  intro k
  have he (i : K) : η.real (A i) = η.real (A k) := by
    obtain ⟨g, hg⟩ := hs (k * i⁻¹)
    have hpre : (fun h => g * h) ⁻¹' A k = A i := by
      ext x
      change κ (g*x) = k ↔ κ x = i
      rw [map_mul, hg, mul_assoc]
      exact ⟨fun h => inv_mul_eq_one.mp (mul_left_cancel (h.trans (mul_one k).symm)) |>.symm,
        fun h => by rw [h, inv_mul_cancel, mul_one]⟩
    unfold Measure.real
    rw [← hpre, measure_preimage_mul]
  have hsum := measureReal_iUnion_fintype (μ := η) (f := A) hd hm hfin
  rw [hu, measureReal_def, hη, ENNReal.toReal_one] at hsum
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  change η.real (A k) = _
  exact eq_inv_of_mul_eq_one_right hsum.symm

theorem partFour :
(∀ (F G K V:Type) [NontriviallyNormedField F]
 [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
 [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
 [Group K] [Fintype K] [TopologicalSpace K] [DiscreteTopology K]
 [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (n:ℕ),
 let E:=Fin n → F
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (ν:MeasureTheory.Measure E) [ν.IsAddHaarMeasure]
 (η:MeasureTheory.Measure G) [η.IsHaarMeasure]
 (L:Set E) (γ:E → G) (κ:G →* K)
 (ρ:K →* (V ≃ₗ[ℂ] V)) (χ:K →* ℂˣ)
 (ell:E →L[F] F) (ψ:F →+ Additive ℂˣ)
 (π:F) (coeff:ℂ) (q mass:ℝ) (s d:ℕ)
 (W:(E → ℂ) →ₗ[ℂ] ℂ),
 let vol:ℝ:=(ν L).toReal
 let ch:=fun t:F => ((Additive.toMul (ψ t):ℂˣ):ℂ)
 let avg:=fun φ:K → ℂ => ∑ k:K,
   ((η {g:G | κ g=k}).toReal*φ k) • (ρ k).toLinearMap
 let P:Module.End ℂ V:=avg (fun k => (χ k:ℂ)⁻¹)
 let iso:=Submodule.span ℂ {v:V | ∀ k:K,ρ k v=(χ k:ℂ) • v}
 IsCompact L → IsOpen L → 0<vol → ν L≠⊤ →
 Measurable γ → Continuous κ → Function.Surjective κ →
 η Set.univ=1 →
 MeasureTheory.Measure.map γ (ν.restrict L)=ENNReal.ofReal vol • η →
 (∀ x∈L,(χ (κ (γ x)):ℂ)=ch (π^(-((2*s:ℕ):ℤ))*ell x)) →
 (∀ φ:K → ℂ,W (L.indicator (fun x => φ (κ (γ x))))=
   vol*LinearMap.trace ℂ V (avg φ)) →
 W (L.indicator (fun x => ch (-π^(-((2*s:ℕ):ℤ))*ell x)))=
   vol*coeff*(q^(s*d):ℝ)*mass →
 (∀ k:K,(η {g:G | κ g=k}).toReal=(Fintype.card K:ℝ)⁻¹) ∧
 P=(Fintype.card K:ℂ)⁻¹ • ∑ k:K,(χ k:ℂ)⁻¹ • (ρ k).toLinearMap ∧
 P*P=P ∧ LinearMap.range P=iso ∧
 ((Module.finrank ℂ iso:ℕ):ℂ)=coeff*(q^(s*d):ℝ)*mass) := by
  classical
  intro F G K V _ _ _ _ _ _ _ _ _ _ _ _ _ _ n E ν _ η _ L γ κ ρ χ ell ψ π coeff q mass s d W
    vol ch avg P iso _ _ hv _ _ hκ hs hη _ hχ hW hvalue
  have hf := uniformFibers η κ hκ hs hη
  have hP : P = (Fintype.card K : ℂ)⁻¹ • ∑ k : K, (χ k : ℂ)⁻¹ • (ρ k).toLinearMap := by
    unfold P avg
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hf, Complex.ofReal_inv, Complex.ofReal_natCast, smul_smul]
  have hproj : LinearMap.IsProj iso P := by
    rw [hP]
    exact twistedProjection ρ χ
  refine ⟨hf, hP, hproj.isIdempotentElem, hproj.range, ?_⟩
  have htest : L.indicator (fun x => ch (-π^(-((2*s:ℕ):ℤ))*ell x)) =
      L.indicator (fun x => (χ (κ (γ x)) : ℂ)⁻¹) := by
    funext x
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hχ x hx, neg_mul]
      unfold ch
      rw [map_neg, toMul_neg, Units.val_inv_eq_inv_val]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hform : W (L.indicator (fun x => (χ (κ (γ x)) : ℂ)⁻¹)) =
      vol * LinearMap.trace ℂ V P := hW (fun k => (χ k : ℂ)⁻¹)
  rw [htest, hform, hproj.trace, mul_assoc, mul_assoc] at hvalue
  have hv0 : (vol : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  exact mul_left_cancel₀ hv0 (by simpa only [mul_assoc] using hvalue)

theorem partSix :
∀ (V:Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
 (G:Type) [Group G] [Fintype G] (ρ:G →* (V ≃ₗ[ℂ] V)) (coeff:ℂ),
 let fixed:=Submodule.span ℂ {v:V | ∀ g:G,ρ g v=v}
 (Fintype.card G:ℂ)⁻¹*∑ g:G,LinearMap.trace ℂ V ((ρ g).toLinearMap)=coeff →
 coeff=(Module.finrank ℂ fixed:ℕ) := by
  classical
  intro V _ _ _ G _ _ ρ coeff fixed h
  have hproj : LinearMap.IsProj fixed
      ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, (ρ g).toLinearMap) := by
    simpa only [fixed, MonoidHom.one_apply, Units.val_one, inv_one, one_smul]
      using twistedProjection ρ (1 : G →* ℂˣ)
  rw [← h, ← hproj.trace, map_smul, map_sum, smul_eq_mul]

end Symplectic123

namespace Symplectic123
open Filter MeasureTheory
open scoped ENNReal Topology

set_option maxHeartbeats 900000 in
theorem partFive : (∀ (F:Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
 [IsUltrametricDist F] [SecondCountableTopology F] (d e:ℕ) (q:ℝ),
 let T:=Fin d → F
 let Z:=Fin e → F
 let E:=T×Z
 letI : MeasurableSpace T:=borel T
 letI : BorelSpace T:=⟨rfl⟩
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (ν:MeasureTheory.Measure T) [ν.IsAddHaarMeasure]
 (μ:MeasureTheory.Measure E) (U:Set T) (Ω:Set E)
 (f:T → Z) (pf:T → F),
 let graph:=fun x:T => (x,f x)
 let mass:=fun k:ℕ => μ {y:E | ‖y‖≤q^(-(k:ℝ))}
 1<q → IsOpen U → (0:T)∈U → IsOpen Ω → (0:E)∈Ω →
 f 0=0 → HasFDerivAt f (0:T →L[F] Z) 0 →
 ContinuousOn f U → ContinuousOn pf U → ‖pf 0‖=1 →
 (∀ k:ℕ,ν {x:T | ‖x‖≤q^(-(k:ℝ))}=
   ENNReal.ofReal (q^(-((k:ℝ)*d)))) →
 μ.restrict Ω=MeasureTheory.Measure.map graph
   ((ν.restrict U).withDensity (fun x => ENNReal.ofReal ‖pf x‖)) →
 ∃ k₀:ℕ,∀ k:ℕ,k₀≤k →
 mass k=ENNReal.ofReal (q^(-((k:ℝ)*d))) ∧
 ∀ (s c:ℕ) (mχ:ℕ) (coeff:ℂ),c≤ s → s-c=k →
 (mχ:ℂ)=coeff*(q^(s*d):ℝ)*(mass k).toReal →
 (mχ:ℂ)=coeff*(q^(c*d):ℝ)) := by
  classical
  intro F _ _ _ _ _ d e q T Z E ν _ μ U Ω f pf graph mass
    hq hU hu hΩ ho hf0 hd hf hp hp0 hv hmap
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have qp : 0 < q := zero_lt_one.trans hq
  have hnear : ∀ᶠ x in 𝓝 (0:T), x ∈ U ∧ ‖f x‖ ≤ ‖x‖ ∧ ‖pf x‖ = 1 := by
    have hdist := (hp.continuousAt (hU.mem_nhds hu)) (Metric.ball_mem_nhds (pf 0) zero_lt_one)
    filter_upwards [hU.mem_nhds hu,hd.isLittleO.bound zero_lt_one,hdist] with x hx hfx hpx
    refine ⟨hx,by simpa [hf0] using hfx,?_⟩
    have hlt : ‖pf x - pf 0‖ < 1 := by
      rw [← dist_eq_norm]
      exact hpx
    have he : ‖pf x‖ = ‖-pf 0‖ := IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (by rw [← sub_eq_add_neg]; exact hlt.trans_le (by rw [norm_neg,hp0]; exact le_max_right _ _))
    simpa [hp0] using he
  obtain ⟨r,hr,hR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  obtain ⟨s,hs,hS⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds ho)
  have hlim : Tendsto (fun k:ℕ => q^(-(k:ℝ))) atTop (𝓝 0) := by
    simp_rw [Real.rpow_neg qp.le,Real.rpow_natCast,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨k₀,hk⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (lt_min hr hs)))
  refine ⟨k₀,?_⟩
  intro k hle
  let A := {x:T | ‖x‖≤q^(-(k:ℝ))}
  let B := {y:E | ‖y‖≤q^(-(k:ℝ))}
  have hA : MeasurableSet A := measurableSet_le continuous_norm.measurable measurable_const
  have hB : MeasurableSet B := measurableSet_le continuous_norm.measurable measurable_const
  have hgood (x:T) (hx:x∈A) : x∈U ∧ ‖f x‖ ≤ ‖x‖ ∧ ‖pf x‖=1 :=
    hR (by rw [Metric.mem_closedBall,dist_zero_right]; exact le_trans hx (lt_min_iff.mp (hk k hle)).1.le)
  have hBU : B ⊆ Ω := by
    intro y hy
    apply hS
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_trans hy (lt_min_iff.mp (hk k hle)).2.le
  have hpre : graph ⁻¹' B = A := by
    ext x
    change ‖(x,f x)‖ ≤ _ ↔ ‖x‖ ≤ _
    rw [Prod.norm_def, max_le_iff]
    exact ⟨And.left,fun hx => ⟨hx,(hgood x hx).2.1.trans hx⟩⟩
  have hg : ContinuousOn graph U := continuousOn_id.prodMk hf
  have hg' := (hg.aemeasurable (μ:=ν) hU.measurableSet).mono_ac
    (withDensity_absolutelyContinuous (ν.restrict U) (fun x => ENNReal.ofReal ‖pf x‖))
  have hm : mass k = ENNReal.ofReal (q^(-((k:ℝ)*d))) := by
    change μ B = _
    have hm' := congrArg (fun m : Measure E => m B) hmap
    rw [Measure.restrict_apply hB,Set.inter_eq_self_of_subset_left hBU,
      Measure.map_apply_of_aemeasurable hg' hB,hpre,withDensity_apply _ hA] at hm'
    rw [hm',setLIntegral_congr_fun hA (g:=fun _ => (1:ENNReal)) (fun x hx => by
      rw [(hgood x hx).2.2,ENNReal.ofReal_one]),setLIntegral_const,one_mul,Measure.restrict_apply hA,
      Set.inter_eq_self_of_subset_left (show A ⊆ U from fun x hx => (hgood x hx).1)]
    exact hv k
  refine ⟨hm,?_⟩
  intro l c m coeff hcl hl he
  rw [he,hm,ENNReal.toReal_ofReal (by positivity),mul_assoc,← Complex.ofReal_mul]
  have hh : l*d = c*d + k*d := by rw [← Nat.add_mul,← hl,Nat.add_sub_of_le hcl]
  rw [hh,pow_add, ← Nat.cast_mul,Real.rpow_neg qp.le,Real.rpow_natCast,
    mul_assoc (q^(c*d)),mul_inv_cancel₀ (by positivity),mul_one]
end Symplectic123

open Symplectic123

theorem Conjectures.EdgePublic.HcSymplecticLatticesMaximalMultiplicity : (by
  classical
  exact ((∀ (F E:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 [AddCommGroup E] [Module F E] [FiniteDimensional F E]
 (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F) (e:E)
 (H:Submodule F E),
 (∀ x,br x x=0) → (∀ x y,B x y=B y x) →
 (∀ x,(∀ y,B x y=0) → x=0) →
 (∀ a x y,B (br a x) y+B x (br a y)=0) →
 IsCompl H (LinearMap.ker ((br.flip) e)) →
 ∃ h:ℕ,∃ b:Module.Basis (Fin h ⊕ Fin h) F H,
 (∀ x y:H,B e (br x.val y.val)=
   ∑ i:Fin h,(b.repr x (Sum.inl i)*b.repr y (Sum.inr i)-
     b.repr x (Sum.inr i)*b.repr y (Sum.inl i))) ∧
 ∀ x:H,((∀ u:H,(∀ i,‖b.repr u i‖≤1) → ‖B e (br x.val u.val)‖≤1) ↔
   ∀ i,‖b.repr x i‖≤1)) ∧
(∀ (F:Type) [NontriviallyNormedField F] [IsUltrametricDist F] (h z:ℕ),
 let H:=(Fin h ⊕ Fin h) → F
 let Z:=Fin z → F
 let E:=H×Z
 ∀ (B:E →ₗ[F] E →ₗ[F] F) (A:E →ₗ[F] E),
 (∀ x,(∀ y,B x y=0) → x=0) →
 (∀ x:H,∀ y:E,B (A (x,0)) y=∑ i:Fin h,
   (x (Sum.inl i)*y.1 (Sum.inr i)-x (Sum.inr i)*y.1 (Sum.inl i))) →
 ∃ dual:E ≃ₗ[F] E,(∀ x:H,dual (x,0)=A (x,0)) ∧
 {v:E | ∀ u:E,‖u‖≤1 → ‖B v u‖≤1}=dual '' {u:E | ‖u‖≤1}) ∧
(∀ (F G:Type) [NontriviallyNormedField F] [IsUltrametricDist F]
 [Group G] (n C D:ℕ) (q:ℝ) (π:F)
 (γ:(Fin n → F) → G) (mul:(Fin n → F) → (Fin n → F) → (Fin n → F))
 (inv:(Fin n → F) → (Fin n → F)) (ell:(Fin n → F) →L[F] F)
 (ψ:F →+ Additive ℂˣ),
 let ball:=fun j:ℕ => {x:Fin n → F | ‖x‖≤q^(-(j:ℝ))}
 1<q → π≠0 → ‖π‖=q⁻¹ → γ 0=1 →
 Set.InjOn γ {x | ‖x‖≤1} →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → γ (mul x y)=γ x*γ y) →
 (∀ x,‖x‖≤1 → γ (inv x)=(γ x)⁻¹) →
 (∀ x y,‖x‖≤1 → ‖y‖≤1 → ‖mul x y-x-y‖≤q^C*‖x‖*‖y‖) →
 (∀ x,‖x‖≤1 → ‖inv x+x‖≤q^C*‖x‖^2) →
 (∀ x,‖ell x‖≤q^D*‖x‖) → (∀ t:F,‖t‖≤1 → ψ t=0) →
 (∃ j₀:ℕ,∀ j:ℕ,j₀≤j → ∃ K:Subgroup G,(K:Set G)=γ '' ball j) ∧
 ∀ s c:ℕ,C+D≤c → C≤ s →
 ∃ V:Subgroup G,∃ χ:V →* ℂˣ,(V:Set G)=γ '' ball (s+c) ∧
 ∀ x∈ball (s+c),∀ v:V,v.val=γ x →
   χ v=Additive.toMul (ψ (π^(-((2*s:ℕ):ℤ))*ell x))) ∧
(∀ (F G K V:Type) [NontriviallyNormedField F]
 [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
 [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
 [Group K] [Fintype K] [TopologicalSpace K] [DiscreteTopology K]
 [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (n:ℕ),
 let E:=Fin n → F
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (ν:MeasureTheory.Measure E) [ν.IsAddHaarMeasure]
 (η:MeasureTheory.Measure G) [η.IsHaarMeasure]
 (L:Set E) (γ:E → G) (κ:G →* K)
 (ρ:K →* (V ≃ₗ[ℂ] V)) (χ:K →* ℂˣ)
 (ell:E →L[F] F) (ψ:F →+ Additive ℂˣ)
 (π:F) (coeff:ℂ) (q mass:ℝ) (s d:ℕ)
 (W:(E → ℂ) →ₗ[ℂ] ℂ),
 let vol:ℝ:=(ν L).toReal
 let ch:=fun t:F => ((Additive.toMul (ψ t):ℂˣ):ℂ)
 let avg:=fun φ:K → ℂ => ∑ k:K,
   ((η {g:G | κ g=k}).toReal*φ k) • (ρ k).toLinearMap
 let P:Module.End ℂ V:=avg (fun k => (χ k:ℂ)⁻¹)
 let iso:=Submodule.span ℂ {v:V | ∀ k:K,ρ k v=(χ k:ℂ) • v}
 IsCompact L → IsOpen L → 0<vol → ν L≠⊤ →
 Measurable γ → Continuous κ → Function.Surjective κ →
 η Set.univ=1 →
 MeasureTheory.Measure.map γ (ν.restrict L)=ENNReal.ofReal vol • η →
 (∀ x∈L,(χ (κ (γ x)):ℂ)=ch (π^(-((2*s:ℕ):ℤ))*ell x)) →
 (∀ φ:K → ℂ,W (L.indicator (fun x => φ (κ (γ x))))=
   vol*LinearMap.trace ℂ V (avg φ)) →
 W (L.indicator (fun x => ch (-π^(-((2*s:ℕ):ℤ))*ell x)))=
   vol*coeff*(q^(s*d):ℝ)*mass →
 (∀ k:K,(η {g:G | κ g=k}).toReal=(Fintype.card K:ℝ)⁻¹) ∧
 P=(Fintype.card K:ℂ)⁻¹ • ∑ k:K,(χ k:ℂ)⁻¹ • (ρ k).toLinearMap ∧
 P*P=P ∧ LinearMap.range P=iso ∧
 ((Module.finrank ℂ iso:ℕ):ℂ)=coeff*(q^(s*d):ℝ)*mass) ∧
(∀ (F:Type) [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
 [IsUltrametricDist F] [SecondCountableTopology F] (d e:ℕ) (q:ℝ),
 let T:=Fin d → F
 let Z:=Fin e → F
 let E:=T×Z
 letI : MeasurableSpace T:=borel T
 letI : BorelSpace T:=⟨rfl⟩
 letI : MeasurableSpace E:=borel E
 letI : BorelSpace E:=⟨rfl⟩
 ∀ (ν:MeasureTheory.Measure T) [ν.IsAddHaarMeasure]
 (μ:MeasureTheory.Measure E) (U:Set T) (Ω:Set E)
 (f:T → Z) (pf:T → F),
 let graph:=fun x:T => (x,f x)
 let mass:=fun k:ℕ => μ {y:E | ‖y‖≤q^(-(k:ℝ))}
 1<q → IsOpen U → (0:T)∈U → IsOpen Ω → (0:E)∈Ω →
 f 0=0 → HasFDerivAt f (0:T →L[F] Z) 0 →
 ContinuousOn f U → ContinuousOn pf U → ‖pf 0‖=1 →
 (∀ k:ℕ,ν {x:T | ‖x‖≤q^(-(k:ℝ))}=
   ENNReal.ofReal (q^(-((k:ℝ)*d)))) →
 μ.restrict Ω=MeasureTheory.Measure.map graph
   ((ν.restrict U).withDensity (fun x => ENNReal.ofReal ‖pf x‖)) →
 ∃ k₀:ℕ,∀ k:ℕ,k₀≤k →
 mass k=ENNReal.ofReal (q^(-((k:ℝ)*d))) ∧
 ∀ (s c:ℕ) (mχ:ℕ) (coeff:ℂ),c≤ s → s-c=k →
 (mχ:ℂ)=coeff*(q^(s*d):ℝ)*(mass k).toReal →
 (mχ:ℂ)=coeff*(q^(c*d):ℝ)) ∧
∀ (V:Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
 (G:Type) [Group G] [Fintype G] (ρ:G →* (V ≃ₗ[ℂ] V)) (coeff:ℂ),
 let fixed:=Submodule.span ℂ {v:V | ∀ g:G,ρ g v=v}
 (Fintype.card G:ℂ)⁻¹*∑ g:G,LinearMap.trace ℂ V ((ρ g).toLinearMap)=coeff →
 coeff=(Module.finrank ℂ fixed:ℕ))) := by
  exact ⟨partOne,partTwo,partThree,partFour,partFive,partSix⟩
