import Mathlib

section
namespace SpinTrial

theorem induce {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (δ : G →* Equiv.Perm (Fin 3)) (H : Subgroup G) (a : G → Fin 3 → A)
    (ho : ∀ i j, IsOpen {g | δ g i = j}) (hH : ∀ g, g ∈ H ↔ δ g 0 = 0)
    (ht : ∀ j, ∃ g, δ g 0 = j)
    (hd : ∀ g h j, (a g j * a h ((δ g).symm j) / a (g*h) j)^2 = 1)
    (q : H →* A) (hc : Continuous q) (hq : ∀ g : H, q g ^ 2 = a g.val 0 ^ 2) :
    ∃ C : G → Fin 3 → A, Continuous C ∧ (∀ g j, C g j ^ 2 = a g j ^ 2) ∧
      ∀ g h j, C (g*h) j = C g j * C h ((δ g).symm j) := by
  classical
  choose t ht using ht
  let i (g : G) (j : Fin 3) := (δ g).symm j
  have hi (g h : G) (j : Fin 3) : i (g*h) j = i h (i g j) := by
    unfold i
    rw [map_mul]
    rfl
  have hi' (j : Fin 3) : i (t j) j = 0 := (δ (t j)).symm_apply_eq.mpr (ht j).symm
  have hcont (j : Fin 3) : Continuous (fun g => i g j) := by
    rw [continuous_def]
    intro U _
    have e : (fun g => i g j) ⁻¹' U = ⋃ l ∈ U, {g | δ g l = j} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · exact fun h => ⟨i g j,h,(δ g).apply_symm_apply _⟩
      · rintro ⟨l,hl,h⟩
        have : i g j = l := (δ g).symm_apply_eq.mpr h.symm
        exact this.symm ▸ hl
    rw [e]
    exact isOpen_iUnion fun l => isOpen_iUnion fun _ => ho l j
  let w (g : G) (j : Fin 3) : H := ⟨(t j)⁻¹ * (g * t (i g j)), by
    apply (hH _).mpr
    rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ht]
    exact (show (δ (t j)).symm (δ g ((δ g).symm j)) = 0 by
      rw [Equiv.apply_symm_apply]
      exact hi' j)⟩
  have hw (g h : G) (j : Fin 3) : w (g*h) j = w g j * w h (i g j) := by
    apply Subtype.ext
    change (t j)⁻¹ * (g*h * t (i (g*h) j)) =
      (t j)⁻¹ * (g * t (i g j)) * ((t (i g j))⁻¹ * (h * t (i h (i g j))))
    rw [hi]
    group
  let b (j : Fin 3) := a (t j) j
  refine ⟨fun g j => b j * q (w g j) / b (i g j), ?_, ?_, ?_⟩
  · refine continuous_pi fun j => ?_
    have hwc : Continuous (fun g => w g j) :=
      (continuous_const.mul (continuous_id.mul
        ((continuous_of_discreteTopology (f := t)).comp (hcont j)))).subtype_mk _
    exact (continuous_const.mul (hc.comp hwc)).div'
      ((continuous_of_discreteTopology (f := b)).comp (hcont j))
  · intro g j
    dsimp only
    have hsq (x y : G) (l : Fin 3) : a x l ^ 2 * a y (i x l) ^ 2 = a (x*y) l ^ 2 := by
      have h := hd x y l
      rw [div_pow,mul_pow,div_eq_one] at h
      exact h
    rw [div_pow,mul_pow,hq,div_eq_iff_eq_mul]
    have h := hsq (t j) (w g j).val j
    rw [hi',show t j * (w g j).val = g * t (i g j) from mul_inv_cancel_left _ _] at h
    exact h.trans (hsq g (t (i g j)) j).symm
  · intro g h j
    dsimp only
    change _ = b j * q (w g j) / b (i g j) * (b (i g j) * q (w h (i g j)) / b (i h (i g j)))
    rw [hi,hw,map_mul]
    simp only [div_eq_mul_inv,mul_assoc,inv_mul_cancel_left]

end SpinTrial
end

section
namespace SpinTrial

theorem criterion :
    (∀ (G k : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Field k] [CharZero k] [IsAlgClosed k] [TopologicalSpace k]
      [IsTopologicalRing k] [T2Space k]
      (δ : G →* Equiv.Perm (Fin 3)) (H : Subgroup G) (a : G → Fin 3 → kˣ),
      let I := Fin 3
      let signs := fun b : I → kˣ => (∏ j, b j) = 1 ∧ ∀ j, b j ^ 2 = 1
      let d := fun (f : G → I → kˣ) (g h : G) (j : I) =>
        f g j * f h ((δ g).symm j) / f (g*h) j
      let mu := fun g : ↥H => a g.val 0 ^ 2
      let square := ∃ q : ↥H →* kˣ, Continuous q ∧ ∀ g, q g ^ 2 = mu g
      let spin := ∃ b : G → I → kˣ, Continuous b ∧ (∀ g, signs (b g)) ∧
        ∀ g h, d b g h = d a g h
      let gspin := ∃ (b : ↥H → I → kˣ) (q : ↥H → kˣ),
        Continuous b ∧ Continuous q ∧ (∀ h, signs (b h)) ∧
        ∀ (g h : ↥H) (j : I),
          b g j * b h ((δ g.val).symm j) / b (g*h) j * d a g.val h.val j =
            if j = 0 then 1 else q g * q h / q (g*h)
      ((∀ i j : I, IsOpen {g | δ g i = j}) →
        (∀ g, (g ∈ H ↔ δ g 0 = 0)) → (∀ j : I, ∃ g, δ g 0 = j) →
        Continuous a → (∀ g, (∏ j, a g j) = 1) →
        (∀ g h, signs (d a g h)) → (gspin ↔ square) ∧ (square ↔ spin))) := by
  classical
  intro G k _ _ _ _ _ _ _ _ _ δ H a I signs d mu square spin gspin ho hH ht ha hprod hd
  have toSq : gspin → square := by
    rintro ⟨b,_,hb,_,hsg,hbda⟩
    let q : H →* kˣ := MonoidHom.mk' (fun g : H => b g 0 * a g.val 0) (by
      intro g h
      have h0 : (δ g.val).symm 0 = 0 :=
        (δ g.val).symm_apply_eq.mpr ((hH _).mp g.property).symm
      have h1 := hbda g h 0
      simp only [d,h0,ite_true,div_mul_div_comm,div_eq_one] at h1
      change b (g*h) 0 * a (g.val*h.val) 0 = (b g 0 * a g.val 0) * (b h 0 * a h.val 0)
      rw [← h1]
      ac_rfl)
    refine ⟨q, ((continuous_apply 0).comp hb).mul
      ((continuous_apply 0).comp (ha.comp continuous_subtype_val)), ?_⟩
    intro g
    change (b g 0 * a g.val 0)^2 = a g.val 0^2
    rw [mul_pow,(hsg g).2,one_mul]
  have toG : spin → gspin := by
    rintro ⟨b,hb,hsg,hdb⟩
    refine ⟨fun g => b g.val,fun _ => 1,hb.comp continuous_subtype_val,continuous_const,
      fun h => hsg h.val,?_⟩
    intro g h j
    change d b g.val h.val j * d a g.val h.val j = _
    rw [hdb,← sq,(hd _ _).2]
    simp
  have toSpin : square → spin := by
    rintro ⟨q,hq,hsq⟩
    obtain ⟨C,hC,hC2,hCmul⟩ :=
      induce δ H a ho hH ht (fun g h => (hd g h).2) q hq hsq
    let U (g : G) := ∏ j, C g j
    have hU : Continuous U := continuous_finsetProd _ fun i _ => (continuous_apply i).comp hC
    have hU2 (g : G) : U g ^ 2 = 1 := by
      unfold U
      rw [← Finset.prod_pow]
      simp_rw [hC2]
      rw [Finset.prod_pow,hprod,one_pow]
    have hUm (g h : G) : U (g*h) = U g * U h := by
      unfold U
      simp_rw [hCmul]
      rw [Finset.prod_mul_distrib,(δ g).symm.prod_comp (C h)]
    refine ⟨fun g j => U g * (a g j / C g j),?_,?_,?_⟩
    · exact continuous_pi fun j => hU.mul (((continuous_apply j).comp ha).div'
        ((continuous_apply j).comp hC))
    · intro g
      constructor
      · dsimp only
        rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,hprod,Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        change U g ^ 3 * (1 / U g) = 1
        rw [pow_succ,hU2,one_mul,one_div,mul_inv_cancel]
      · intro j
        dsimp only
        rw [mul_pow,hU2,one_mul,div_pow,hC2,div_self']
    · intro g h
      funext j
      dsimp only [d]
      rw [hUm,hCmul,mul_mul_mul_comm (U g),mul_div_mul_left_eq_div,div_mul_div_comm,
        div_div_div_comm,div_self',div_one]
  exact ⟨⟨toSq,toG ∘ toSpin⟩,⟨toSpin,toSq ∘ toG⟩⟩

end SpinTrial
end

section
namespace SpinTrial

theorem frob (F : Type) [Field F] [CharP F 5] [Fintype F] :
    let L := AlgebraicClosure (RatFunc F)
    let emb := algebraMap (RatFunc F) L
    ∃ τ : L ≃+* L, (∀ x : F, τ (emb (RatFunc.C x)) = emb (RatFunc.C (x ^ 5))) ∧
      τ (emb RatFunc.X) = emb RatFunc.X := by
  intro L emb
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e := Polynomial.mapEquiv (frobeniusEquiv F 5)
  let t : RatFunc F ≃+* RatFunc F := IsFractionRing.ringEquivOfRingEquiv e
  have ht (P : Polynomial F) : t (algebraMap (Polynomial F) (RatFunc F) P) =
      algebraMap (Polynomial F) (RatFunc F) (e P) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e P
  let τ := IsAlgClosure.equivOfEquiv L L t
  have hτ (x : RatFunc F) : τ (emb x) = emb (t x) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L t x
  refine ⟨τ, ?_, ?_⟩
  · intro x
    rw [hτ, ← RatFunc.algebraMap_C, ht]
    simp only [e, Polynomial.mapEquiv_apply, Polynomial.map_C, RatFunc.algebraMap_C]
    rfl
  · rw [hτ, ← RatFunc.algebraMap_X, ht]
    simp only [e, Polynomial.mapEquiv_apply, Polynomial.map_X]

end SpinTrial
end

section
namespace SpinTrial

private theorem simple_zero {F : Type} [Field F] (b : F) (p q : Polynomial F)
    (hq : q.eval b ≠ 0) : p^2 ≠ (Polynomial.X - Polynomial.C b) * q := by
  intro h
  have hp : p.eval b = 0 := by
    have hh := congrArg (Polynomial.eval b) h
    simpa using hh
  obtain ⟨r,hr⟩ := Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot b from hp)
  rw [pow_two, hr, mul_assoc] at h
  have he := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero b) h
  apply hq
  rw [← he]
  simp

theorem indep : (by
  classical
  exact
    ∀ (F : Type) [Field F] [CharP F 5] [Fintype F] (a : F),
      (Fintype.card F = 125 → a^5 ≠ a →
        let X := (RatFunc.X : RatFunc F)
        let c : F →+* RatFunc F := RatFunc.C
        let R : Fin 5 → RatFunc F := ![X - c a, X - c (a^5), X - c (a^25), X, c 2]
        (∀ S : Finset (Fin 5), (S.Nonempty → ∀ z : RatFunc F, z^2 ≠ ∏ i ∈ S, R i)) ∧
        a ^ 125 = a ∧ (¬ ∃ z : F, z^2 = 2))) := by
  intro F _ _ _ a hc ha X c R
  have hf : a^125 = a := hc ▸ FiniteField.pow_card a
  have htwo : (2 : F) ≠ 0 := by
    have h := (CharP.cast_eq_zero_iff F 5 2).not.mpr (by decide)
    simpa using h
  have hns : ¬ ∃ z : F, z^2 = 2 := by
    rintro ⟨z,hz⟩
    have hz0 : z ≠ 0 := fun h => htwo (by simpa [h] using hz.symm)
    have he := FiniteField.pow_card_sub_one_eq_one z hz0
    rw [hc, show 125 - 1 = 2 * 62 by decide, pow_mul, hz] at he
    have hm : ((2^62 : ℕ) : F) = ((1 : ℕ) : F) := by rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; exact he
    exact (by decide : ¬ (2^62 : ℕ) % 5 = 1 % 5) ((CharP.cast_eq_iff_mod_eq F 5).mp hm)
  refine ⟨?_,hf,hns⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have ha5 : a^5 ≠ 0 := pow_ne_zero _ ha0
  have ha25 : a^25 ≠ 0 := pow_ne_zero _ ha0
  have h25 : a^25 ≠ a := by
    intro h
    apply ha
    rw [← hf]
    calc
      (a^125)^5 = a^5 := by rw [hf]
      _ = (a^25)^5 := by rw [h]
      _ = a^125 := by rw [← pow_mul]
  have h255 : a^25 ≠ a^5 := by
    intro h
    apply ha
    calc
      a^5 = a^25 := h.symm
      _ = (a^5)^5 := pow_mul a 5 5
      _ = (a^25)^5 := congrArg (fun t : F => t^5) h.symm
      _ = a^125 := (pow_mul a 25 5).symm
      _ = a := hf
  let b : Fin 5 → F := ![a,a^5,a^25,0,0]
  let P : Fin 5 → Polynomial F := fun i =>
    if i = 4 then Polynomial.C 2 else Polynomial.X - Polynomial.C (b i)
  have hP (i : Fin 5) : algebraMap (Polynomial F) (RatFunc F) (P i) = R i := by
    fin_cases i <;> simp [P,b,R,c,X,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
  have binj (i j : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) (hne : i ≠ j) : b i ≠ b j := by
    fin_cases i <;> fin_cases j <;> first
      | exact (hi rfl).elim | exact (hj rfl).elim | exact (hne rfl).elim
      | exact ha | exact ha.symm | exact h25 | exact h25.symm
      | exact h255 | exact h255.symm | exact ha0 | exact ha0.symm
      | exact ha5 | exact ha5.symm | exact ha25 | exact ha25.symm
  intro S hS z hz
  have hz' : z^2 = algebraMap (Polynomial F) (RatFunc F) (∏ i ∈ S, P i) := by
    rw [map_prod, hz]
    exact Finset.prod_congr rfl fun i _ => (hP i).symm
  obtain ⟨p,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := Polynomial F) (x := z) (n := 2) (by decide) (by rw [hz']; exact isIntegral_algebraMap)
  rw [← map_pow] at hz'
  have he := RatFunc.algebraMap_injective F hz'
  by_cases h4 : ∀ i ∈ S, i = 4
  · have hs4 := Finset.eq_singleton_iff_unique_mem.mpr
      (show (4 : Fin 5) ∈ S ∧ ∀ i ∈ S, i = 4 from
        ⟨by obtain ⟨i,hi⟩ := hS; simpa [h4 i hi] using hi, h4⟩)
    rw [hs4, Finset.prod_singleton] at he
    apply hns
    exact ⟨p.eval 0, by simpa [P] using congrArg (Polynomial.eval 0) he⟩
  · push Not at h4
    obtain ⟨i,hi,hi4⟩ := h4
    rw [← Finset.mul_prod_erase S P hi,
      show P i = Polynomial.X - Polynomial.C (b i) by simp [P,hi4]] at he
    apply simple_zero (b i) _ _ _ he
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    by_cases hj4 : j = 4
    · simpa [P,hj4] using htwo
    · simpa [P,hj4] using sub_ne_zero.mpr (binj i j hi4 hj4 (Finset.mem_erase.mp hj).1.symm)

end SpinTrial
end

section
namespace SpinTrial
open Finset

theorem signs_comb {L G : Type} [Field L] [NeZero (2 : L)] [Group G]
    (χ : Fin 5 → G →* L) (hsign : ∀ i g, χ i g = 1 ∨ χ i g = -1)
    (h : ∀ S : Finset (Fin 5), S.Nonempty → ∃ g : G, ∏ i ∈ S, χ i g = -1)
    (e : Fin 5 → Bool) : ∃ g : G, ∀ i, χ i g = if e i then -1 else 1 := by
  classical
  let ψ := fun S : Finset (Fin 5) => ∏ i ∈ S, χ i
  have sq (g : G) (S : Finset (Fin 5)) :
      (∏ i ∈ S, χ i g) * (∏ i ∈ S, χ i g) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    rcases hsign i g with h|h <;> simp [h]
  have hinj : Function.Injective ψ := by
    intro S T he
    by_contra hne
    have hd : ((S ∪ T) \ (S ∩ T)).Nonempty := by
      by_contra hd
      apply hne
      ext i
      constructor
      · intro hi
        by_contra hj
        exact hd ⟨i,mem_sdiff.mpr ⟨mem_union_left _ hi,fun hu => hj (mem_inter.mp hu).2⟩⟩
      · intro hi
        by_contra hj
        exact hd ⟨i,mem_sdiff.mpr ⟨mem_union_right _ hi,fun hu => hj (mem_inter.mp hu).1⟩⟩
    obtain ⟨g,hg⟩ := h _ hd
    have he' : (∏ i ∈ S, χ i g) = ∏ i ∈ T, χ i g := by
      simpa only [ψ,MonoidHom.finsetProd_apply] using DFunLike.congr_fun he g
    have hsub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
    have bad : (-1 : L) = 1 := by
      calc
        _ = (∏ i ∈ (S ∪ T) \ (S ∩ T), χ i g) *
              ((∏ i ∈ S ∩ T, χ i g) * (∏ i ∈ S ∩ T, χ i g)) := by rw [hg,sq,mul_one]
        _ = _ := by rw [← mul_assoc,prod_sdiff hsub,prod_union_inter,he',sq]
    exact NeZero.ne (2:L) (by simpa only [bad,one_add_one_eq_two] using neg_add_cancel (1:L))
  let ε := fun i => if e i then (-1 : L) else 1
  let c := fun S : Finset (Fin 5) => ∏ i ∈ S, ε i
  have hli := (linearIndependent_monoidHom G L).comp ψ hinj
  by_contra hno
  have hz : ∑ S : Finset (Fin 5), c S • (ψ S : G → L) = 0 := by
    ext g
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,c,ψ,
      MonoidHom.finsetProd_apply,← prod_mul_distrib, ← powerset_univ (α := Fin 5)]
    rw [← prod_one_add (f := fun i => ε i * χ i g)]
    have hbad : ¬ ∀ i, χ i g = ε i := fun hge => hno ⟨g,hge⟩
    obtain ⟨i,hi⟩ := not_forall.mp hbad
    apply prod_eq_zero (mem_univ i)
    unfold ε at *
    rcases hsign i g with he|he <;> cases hbi : e i <;> simp_all only [ite_true,
      Bool.false_eq_true,ite_false, mul_one,one_mul,add_neg_cancel,not_true_eq_false]
  have hzero := Fintype.linearIndependent_iff.mp hli c hz ∅
  simp [c] at hzero

end SpinTrial
end

section
namespace SpinTrial

open Polynomial in

private theorem negative_root {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
    (u : K) (x : L) (hu : ∀ z : K, z ^ 2 ≠ u) (hx : x ^ 2 = algebraMap K L u) :
    ∃ g : L ≃ₐ[K] L, g x = -x := by
  have hirr := irreducible_X_pow_sub_C_of_prime Nat.prime_two hu
  have hroot : aeval x (X ^ 2 - C u) = 0 := by simp [hx]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot
    (monic_X_pow_sub_C u (by decide))
  apply minpoly.exists_algEquiv_of_root' (show IsAlgebraic K x from ⟨_, hirr.ne_zero, hroot⟩)
  rw [← hmin]
  simp [hx]

theorem signs_auto {K : Type} [Field K] [NeZero (2 : K)]
    (R : Fin 5 → K) (s : Fin 5 → AlgebraicClosure K)
    (hi : ∀ S : Finset (Fin 5), S.Nonempty → ∀ z : K, z^2 ≠ ∏ i ∈ S, R i)
    (hs : ∀ i, s i ^ 2 = algebraMap K (AlgebraicClosure K) (R i)) (e : Fin 5 → Bool) :
    ∃ φ : AlgebraicClosure K ≃+* AlgebraicClosure K,
      (∀ y : K, φ (algebraMap K (AlgebraicClosure K) y) = algebraMap K (AlgebraicClosure K) y) ∧
      ∀ i, φ (s i) = if e i then -s i else s i := by
  let L := AlgebraicClosure K
  let G := L ≃ₐ[K] L
  have hne (i : Fin 5) : s i ≠ 0 := by
    intro h
    apply hi {i} (Finset.singleton_nonempty _) 0
    rw [Finset.prod_singleton]
    apply (algebraMap K L).injective
    simp [L, ← hs, h]
  have hpm (i : Fin 5) (g : G) : g (s i) = s i ∨ g (s i) = -s i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hs, AlgEquiv.commutes]
  let χ : Fin 5 → G →* L := fun i =>
    { toFun := fun g => g (s i) / s i
      map_one' := div_self (hne i)
      map_mul' := by
        intro g h
        change g (h (s i)) / s i = g (s i) / s i * (h (s i) / s i)
        rcases hpm i h with hp | hp <;> rw [hp] <;> simp [neg_div, hne i] }
  have hsign (i : Fin 5) (g : G) : χ i g = 1 ∨ χ i g = -1 := by
    change g (s i) / s i = 1 ∨ g (s i) / s i = -1
    rcases hpm i g with hp | hp <;> rw [hp] <;> simp [hne i]
  have hsub (S : Finset (Fin 5)) (hS : S.Nonempty) : ∃ g : G, ∏ i ∈ S, χ i g = -1 := by
    have hsq : (∏ i ∈ S, s i) ^ 2 = algebraMap K (AlgebraicClosure K) (∏ i ∈ S, R i) := by
      rw [← Finset.prod_pow, map_prod]
      exact Finset.prod_congr rfl (fun i _ => hs i)
    obtain ⟨g, hg⟩ := negative_root _ _ (hi S hS) hsq
    refine ⟨g, ?_⟩
    change ∏ i ∈ S, g (s i) / s i = -1
    rw [Finset.prod_div_distrib, ← map_prod, hg, neg_div,
      div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hne i)]
  let _ : NeZero (2 : L) := ⟨by
    simpa only [map_ofNat] using ((map_ne_zero (algebraMap K L)).mpr (NeZero.ne (2 : K)))⟩
  obtain ⟨g, hg⟩ := signs_comb χ hsign hsub e
  refine ⟨g.toRingEquiv, g.commutes, ?_⟩
  intro i
  have hv := (div_eq_iff (hne i)).mp (hg i)
  change g (s i) = _
  rw [hv]
  split <;> simp

end SpinTrial
end

section
namespace SpinTrial

theorem local_failure : (∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      let D := Fin 4 → ℤ
      let root := fun x : D =>
        (∑ i, x i*x i) - x 0*(x 1+x 2+x 3) = 1
      let I := Bool × Fin 4
      let M := Matrix I I k
      let S := fun z : k => Matrix.diagonal (fun i : I =>
        if i.1 = decide (i.2 = 3) then z else -z)
      let N := fun d : Fin 4 → kˣ => Matrix.of fun i j : I =>
        if i.1 ≠ j.1 ∧ i.2 = j.2 then
          (if i.1 then (d i.2 : k) else (d i.2 : k)⁻¹) else 0
      (∀ (h : Fin 4 → k) (v : D → k),
        (h = -h → (∀ x : D, (¬ root x → v x = 0)) →
          (∀ (x : D) (i : Fin 4), (-1 : k) ^ x i * v x = v x) →
          h = 0 ∧ v = 0)) ∧
      ∀ (z : k) (d : Fin 4 → kˣ), (z^2 = -1 →
        S z ^ 2 = -(1 : M) ∧ N d * S z ≠ S z ^ 125 * N d)) := by
  intro k _ _ _ D root I M S N
  constructor
  · intro h v hh hv hsign
    constructor
    · funext i
      exact CharZero.neg_eq_self_iff.mp (congrFun hh.symm i)
    · funext x
      change v x = 0
      by_cases hx : root x
      · by_contra hne
        have he (i : Fin 4) : Even (x i) := by
          by_contra hi
          have ht := hsign x i
          rw [neg_one_zpow_eq_ite, ite_eq_right hi, neg_one_mul] at ht
          exact hne (CharZero.neg_eq_self_iff.mp ht)
        apply Int.not_even_one
        unfold root at hx
        rw [← hx]
        have hs : Even (∑ i, x i * x i) :=
          Finset.even_sum _ fun i _ => (he i).mul_right _
        exact hs.sub ((he 0).mul_right _)
      · exact hv x hx
  · intro z d hz
    have hs : S z ^ 2 = -(1 : M) := by
      unfold S
      rw [pow_two, Matrix.diagonal_mul_diagonal]
      have hd : (fun i : I =>
          (if i.1 = decide (i.2 = 3) then z else -z) *
          (if i.1 = decide (i.2 = 3) then z else -z)) = fun _ => (-1 : k) := by
        funext i
        split <;> simpa only [neg_mul_neg, pow_two] using hz
      rw [hd]
      exact (Matrix.diagonal_neg (fun _ : I => (1 : k))).symm
    refine ⟨hs, ?_⟩
    have h4 : S z ^ 4 = 1 := by
      change (S z) ^ (2 * 2 : ℕ) = 1
      rw [pow_mul, hs, pow_two, neg_mul_neg, one_mul]
    have h125 : S z ^ 125 = S z := by
      rw [show 125 = 4 * 31 + 1 by rfl, pow_succ, pow_mul, h4, one_pow, one_mul]
    rw [h125]
    intro he
    have hentry := congrArg (fun A : M => A (true, 3) (false, 3)) he
    change (N d * S z) (true, 3) (false, 3) = (S z * N d) (true, 3) (false, 3) at hentry
    simp [S, N, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hz0 : z = 0 := by
      apply CharZero.neg_eq_self_iff.mp
      apply mul_left_cancel₀ (d 3).ne_zero
      rw [mul_neg, mul_comm _ z]
      simpa only [mul_comm] using hentry
    rw [hz0, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz
    exact neg_ne_zero.mpr one_ne_zero hz.symm

end SpinTrial
end

theorem Conjectures.LanglandsBridges.TrialitySpinLiftAndLocalFailure : (by
  classical
  exact
    (∀ (G k : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Field k] [CharZero k] [IsAlgClosed k] [TopologicalSpace k]
      [IsTopologicalRing k] [T2Space k]
      (δ : G →* Equiv.Perm (Fin 3)) (H : Subgroup G) (a : G → Fin 3 → kˣ),
      let I := Fin 3
      let signs := fun b : I → kˣ => (∏ j, b j) = 1 ∧ ∀ j, b j ^ 2 = 1
      let d := fun (f : G → I → kˣ) (g h : G) (j : I) =>
        f g j * f h ((δ g).symm j) / f (g*h) j
      let mu := fun g : ↥H => a g.val 0 ^ 2
      let square := ∃ q : ↥H →* kˣ, Continuous q ∧ ∀ g, q g ^ 2 = mu g
      let spin := ∃ b : G → I → kˣ, Continuous b ∧ (∀ g, signs (b g)) ∧
        ∀ g h, d b g h = d a g h
      let gspin := ∃ (b : ↥H → I → kˣ) (q : ↥H → kˣ),
        Continuous b ∧ Continuous q ∧ (∀ h, signs (b h)) ∧
        ∀ (g h : ↥H) (j : I),
          b g j * b h ((δ g.val).symm j) / b (g*h) j * d a g.val h.val j =
            if j = 0 then 1 else q g * q h / q (g*h)
      ((∀ i j : I, IsOpen {g | δ g i = j}) →
        (∀ g, (g ∈ H ↔ δ g 0 = 0)) → (∀ j : I, ∃ g, δ g 0 = j) →
        Continuous a → (∀ g, (∏ j, a g j) = 1) →
        (∀ g h, signs (d a g h)) → (gspin ↔ square) ∧ (square ↔ spin))) ∧
    (∀ (F : Type) [Field F] [CharP F 5] [Fintype F] (a : F),
      (Fintype.card F = 125 → a^5 ≠ a →
        let X := (RatFunc.X : RatFunc F)
        let c : F →+* RatFunc F := RatFunc.C
        let R : Fin 5 → RatFunc F := ![X - c a, X - c (a^5), X - c (a^25), X, c 2]
        (∀ S : Finset (Fin 5), (S.Nonempty → ∀ z : RatFunc F, z^2 ≠ ∏ i ∈ S, R i)) ∧
        a ^ 125 = a ∧ (¬ ∃ z : F, z^2 = 2) ∧
        (let L := AlgebraicClosure (RatFunc F)
         let emb := algebraMap (RatFunc F) L
         let rot : Fin 5 → Fin 5 := ![1, 2, 0, 3, 4]
         ∃ s : Fin 5 → L, (∀ i, s i ^ 2 = emb (R i)) ∧
           (∀ e : Fin 5 → Bool, ∃ φ : L ≃+* L,
             (∀ y : RatFunc F, φ (emb y) = emb y) ∧
             ∀ i, φ (s i) = if e i then -s i else s i) ∧
           ∃ τ : L ≃+* L, (∀ x : F, τ (emb (c x)) = emb (c (x ^ 5))) ∧
             τ (emb X) = emb X ∧ ∀ i, τ (s i) = s (rot i)))) ∧
    (∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      let D := Fin 4 → ℤ
      let root := fun x : D =>
        (∑ i, x i*x i) - x 0*(x 1+x 2+x 3) = 1
      let I := Bool × Fin 4
      let M := Matrix I I k
      let S := fun z : k => Matrix.diagonal (fun i : I =>
        if i.1 = decide (i.2 = 3) then z else -z)
      let N := fun d : Fin 4 → kˣ => Matrix.of fun i j : I =>
        if i.1 ≠ j.1 ∧ i.2 = j.2 then
          (if i.1 then (d i.2 : k) else (d i.2 : k)⁻¹) else 0
      (∀ (h : Fin 4 → k) (v : D → k),
        (h = -h → (∀ x : D, (¬ root x → v x = 0)) →
          (∀ (x : D) (i : Fin 4), (-1 : k) ^ x i * v x = v x) →
          h = 0 ∧ v = 0)) ∧
      ∀ (z : k) (d : Fin 4 → kˣ), (z^2 = -1 →
        S z ^ 2 = -(1 : M) ∧ N d * S z ≠ S z ^ 125 * N d))) := by
  classical
  refine ⟨SpinTrial.criterion,?_,SpinTrial.local_failure⟩
  intro F _ _ _ a hc ha X c R
  obtain ⟨hi,h125,h2⟩ := SpinTrial.indep F a hc ha
  refine ⟨hi,h125,h2,?_⟩
  intro L emb rot
  have : NeZero (2 : RatFunc F) := by
    have hf : (2 : F) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff F 5 2).not.mpr (by decide)
    exact ⟨by simpa only [map_ofNat] using (map_ne_zero (RatFunc.C : F →+* RatFunc F)).mpr hf⟩
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (emb (R i)) zero_lt_two
  refine ⟨s,hs,SpinTrial.signs_auto R s hi hs,?_⟩
  obtain ⟨τ,hcτ,hXτ⟩ := SpinTrial.frob F
  change ∀ x : F, τ (emb (c x)) = emb (c (x ^ 5)) at hcτ
  change τ (emb X) = emb X at hXτ
  have hR (i : Fin 5) : τ (emb (R i)) = emb (R (rot i)) := by
    fin_cases i
    · change τ (emb (X - c a)) = emb (X - c (a ^ 5))
      rw [map_sub,map_sub,hXτ,hcτ,map_sub]
    · change τ (emb (X - c (a ^ 5))) = emb (X - c (a ^ 25))
      rw [map_sub,map_sub,hXτ,hcτ,← pow_mul,map_sub]
    · change τ (emb (X - c (a ^ 25))) = emb (X - c a)
      rw [map_sub,map_sub,hXτ,hcτ,← pow_mul,show (25 : ℕ)*5 = 125 from rfl,h125,map_sub]
    · exact hXτ
    · change τ (emb (c 2)) = emb (c 2)
      rw [map_ofNat c, map_ofNat emb, map_ofNat τ]
  have choices (i : Fin 5) : ∃ b : Bool, τ (if b then -s i else s i) = s (rot i) := by
    have hh : τ (s i) ^ 2 = s (rot i) ^ 2 := by rw [← map_pow,hs,hs,hR]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,by simp [h]⟩
  choose e he using choices
  obtain ⟨φ,hbase,hφ⟩ := SpinTrial.signs_auto R s hi hs e
  refine ⟨φ.trans τ,?_,?_,?_⟩
  · intro x
    exact (congrArg τ (hbase (c x))).trans (hcτ x)
  · exact (congrArg τ (hbase X)).trans hXτ
  · intro i
    exact (congrArg τ (hφ i)).trans (he i)
