import Mathlib

namespace MinusculeSheetAux

theorem tuple_transitive {n : ℕ} {G W S : Type*} [Group G] [Group W] [MulAction W S]
    (proj : Fin n → G →* W) (E : Fin n → Subgroup G) (s : W)
    (hsurj : ∀ i, Function.Surjective (proj i))
    (hin : ∀ i, ∃ g, g ∈ E i ∧ proj i g = s)
    (hoff : ∀ i j, i ≠ j → ∀ g, g ∈ E i → proj j g = 1)
    (hgen : Subgroup.closure (Set.range fun w : W => w * s * w⁻¹) = ⊤)
    (htr : ∀ u v : S, ∃ w : W, w • u = v) :
    ∀ u v : Fin n → S, ∃ g : G, ∀ i, proj i g • u i = v i := by
  classical
  have hone : ∀ i (w : W), ∃ g : G, proj i g = w ∧ ∀ j, j ≠ i → proj j g = 1 := by
    intro i
    let T : Subgroup G :=
      { carrier := {g | ∀ j, j ≠ i → proj j g = 1}
        mul_mem' := fun {x y} hx hy j hj => by rw [map_mul, hx j hj, hy j hj, mul_one]
        one_mem' := fun j _ => map_one _
        inv_mem' := fun {x} hx j hj => by rw [map_inv, hx j hj, inv_one] }
    have htop : T.map (proj i) = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro _ ⟨w, rfl⟩
      obtain ⟨h, rfl⟩ := hsurj i w
      obtain ⟨g0, hg0, hg0s⟩ := hin i
      rw [SetLike.mem_coe, Subgroup.mem_map]
      refine ⟨h * g0 * h⁻¹, ?_, ?_⟩
      · intro j hj
        show proj j (h * g0 * h⁻¹) = 1
        rw [map_mul, map_mul, map_inv, hoff i j (Ne.symm hj) g0 hg0, mul_one, mul_inv_cancel]
      · show proj i (h * g0 * h⁻¹) = proj i h * s * (proj i h)⁻¹
        rw [map_mul, map_mul, map_inv, hg0s]
    intro w
    have hw : w ∈ T.map (proj i) := by rw [htop]; exact Subgroup.mem_top w
    obtain ⟨g, hgT, hgw⟩ := Subgroup.mem_map.1 hw
    exact ⟨g, hgw, hgT⟩
  have hall : ∀ w : Fin n → W, ∃ g : G, ∀ i, proj i g = w i := by
    intro w
    have key : ∀ T : Finset (Fin n), ∃ g : G,
        (∀ i ∈ T, proj i g = w i) ∧ (∀ i ∉ T, proj i g = 1) := by
      intro T
      refine Finset.induction_on T ?_ ?_
      · exact ⟨1, fun i hi => by simp at hi, fun i _ => map_one _⟩
      · intro a T ha ih
        obtain ⟨g, hg1, hg2⟩ := ih
        obtain ⟨ga, hga1, hga2⟩ := hone a (w a)
        refine ⟨g * ga, fun i hi => ?_, fun i hi => ?_⟩
        · rw [map_mul]
          rcases Finset.mem_insert.1 hi with rfl | hiT
          · rw [hg2 i ha, hga1, one_mul]
          · have hia : i ≠ a := fun h => ha (h ▸ hiT)
            rw [hg1 i hiT, hga2 i hia, mul_one]
        · rw [Finset.mem_insert, not_or] at hi
          rw [map_mul, hg2 i hi.2, hga2 i hi.1, mul_one]
    obtain ⟨g, hg, -⟩ := key Finset.univ
    exact ⟨g, fun i => hg i (Finset.mem_univ i)⟩
  intro u v
  choose w hw using fun i => htr (u i) (v i)
  obtain ⟨g, hg⟩ := hall w
  exact ⟨g, fun i => by rw [hg i, hw i]⟩

theorem ringKrullDim_eq_of_integral_faithful {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  show Order.krullDim (PrimeSpectrum S) = Order.krullDim (PrimeSpectrum R)
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono
      (fun Q : PrimeSpectrum S => (⟨Q.asIdeal.under R, inferInstance⟩ : PrimeSpectrum R)) ?_
    intro Q Q' hQ
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hQ ⊢
    exact Ideal.IsIntegral.under_lt_under hQ
  · refine iSup_le fun l => ?_
    obtain ⟨P, -, hP, hPl⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S)
      (RelSeries.head l).asIdeal ⊥ (by
        rw [Ideal.under, ← RingHom.ker_eq_comap_bot,
          (RingHom.injective_iff_ker_eq_bot _).1 hinj]
        exact bot_le)
    haveI := hP
    haveI : P.LiesOver (RelSeries.head l).asIdeal := ⟨hPl.symm⟩
    obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

end MinusculeSheetAux

open MinusculeSheetAux in
theorem Conjectures.LanglandsBridges.MinusculeSheetGeometricIntegrality : (by
  classical
  exact
    ∀ (n N : ℕ) (k H V G W S F A : Type*) [Field k] [Zero V]
      [Group G] [Group W] [MulAction W S] [Nonempty S] [Field F]
      [CommRing A] [Nontrivial A]
      [Algebra (MvPolynomial (Fin N) k) A]
      [Module.Finite (MvPolynomial (Fin N) k) A]
      [Module.Free (MvPolynomial (Fin N) k) A]
      (lo : Fin n → H → V) (hi : Fin n → H → k) (disc : V → k → k)
      (proj : Fin n → G →* W) (inert : Set H → Subgroup G)
      (s : W) (act : G →* (F ≃+* F))
      (wt : A → ℕ) (sym : ℕ → A → (Fin n → S) → F),
      let branch := fun i => {x : H | disc (lo i x) (hi i x) = 0}
      let move := fun (g : G) (p : Fin n → S) (i : Fin n) => proj i g • p i
      let dim := fun d : ℕ => (↑(d : ENat) : WithBot ENat)
      disc 0 0 = 0 → disc 0 1 ≠ 0 →
      (∀ i j, (i ≠ j → ∃ x, lo i x = 0 ∧ lo j x = 0 ∧ hi i x = 0 ∧ hi j x = 1)) →
      (∀ i, Function.Surjective (proj i)) →
      (∀ i, ∃ g, g ∈ inert (branch i) ∧ proj i g = s) →
      (∀ i j, (branch i ≠ branch j → ∀ g, (g ∈ inert (branch i) → proj j g = 1))) →
      Subgroup.closure (Set.range fun w : W => w * s * w⁻¹) = ⊤ →
      (∀ u v : S, ∃ w : W, w • u = v) →
      (∀ d p, sym d 0 p = 0) →
      (∀ a, (a ≠ 0 → ∃ p, sym (wt a) a p ≠ 0)) →
      (∀ a b p, sym (wt a + wt b) (a*b) p = sym (wt a) a p * sym (wt b) b p) →
      (∀ a g p, sym (wt a) a (move g p) = act g (sym (wt a) a p)) →
      (∀ u v : Fin n → S, ∃ g, move g u = v) ∧
      IsDomain A ∧ ringKrullDim A = dim N ∧
      (∀ (R B : Type*) [CommRing R] [IsDomain R] [CommRing B] [Nontrivial B]
        [Algebra R B] [Module.Free R B] [Module.Finite R B] (res : B →+* A),
        (ringKrullDim R = dim (N+n) →
          (∀ b, (res b = 0 → ∃ r : R, r ≠ 0 ∧ r • b = 0)) →
          IsDomain B ∧ ringKrullDim B = dim (N+n)))) := by
  intro n N k H V G W S F A _ _ _ _ _ _ _ _ _ _ _ _ lo hi disc proj inert s act wt sym
    branch move dim h00 h01 hsep hsurj hinert hoff hgen htr hzero hnz hmul hequiv
  classical
  have hbr : ∀ i j, i ≠ j → branch i ≠ branch j := by
    intro i j hij heq
    obtain ⟨x, h1, h2, h3, h4⟩ := hsep i j hij
    have hxi : x ∈ branch i := by
      show disc (lo i x) (hi i x) = 0
      rw [h1, h3]
      exact h00
    rw [heq] at hxi
    have hxj : disc (lo j x) (hi j x) = 0 := hxi
    rw [h2, h4] at hxj
    exact h01 hxj
  have htrans : ∀ u v : Fin n → S, ∃ g, move g u = v := by
    intro u v
    obtain ⟨g, hg⟩ := tuple_transitive proj (fun i => inert (branch i)) s hsurj hinert
      (fun i j hij g hg => hoff i j (hbr i j hij) g hg) hgen htr u v
    exact ⟨g, funext hg⟩
  have hall : ∀ a : A, a ≠ 0 → ∀ p, sym (wt a) a p ≠ 0 := by
    intro a ha p
    obtain ⟨q, hq⟩ := hnz a ha
    obtain ⟨g, hg⟩ := htrans q p
    rw [← hg, hequiv]
    intro h
    apply hq
    apply (act g).injective
    rw [h, map_zero]
  haveI : NoZeroDivisors A := ⟨fun {a b} hab => by
    by_contra h
    rw [not_or] at h
    obtain ⟨p⟩ := (inferInstance : Nonempty (Fin n → S))
    have e := hmul a b p
    rw [hab, hzero] at e
    exact mul_ne_zero (hall a h.1 p) (hall b h.2 p) e.symm⟩
  haveI hdom : IsDomain A := NoZeroDivisors.to_isDomain A
  haveI : Algebra.IsIntegral (MvPolynomial (Fin N) k) A := Algebra.IsIntegral.of_finite _ _
  have hdimA : ringKrullDim A = dim N := by
    rw [ringKrullDim_eq_of_integral_faithful
        (FaithfulSMul.algebraMap_injective (MvPolynomial (Fin N) k) A),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp [dim]
  refine ⟨htrans, hdom, hdimA, ?_⟩
  intro R B _ _ _ _ _ _ _ res hR htor
  haveI : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have hres : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨r, hr, hrb⟩ := htor b hb
    exact (smul_eq_zero.1 hrb).resolve_left hr
  refine ⟨Function.Injective.isDomain res hres, ?_⟩
  rw [ringKrullDim_eq_of_integral_faithful (FaithfulSMul.algebraMap_injective R B), hR]
