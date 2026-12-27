import Mathlib
import Conjectures.GeneralizedRamanujan.LocalShtukaTower

-- Matrix growth and adjoin induction adapted from the verified modules
-- LocalShtukaTower.AnalyticChain and ShtukaCoordinateGrowth (Apache-2.0).
open ResearchSupport.Defs.Ramanujan.C3.Disc
open PowerSeries in
theorem annPole {R : Type} [CommRing R] (x : Punctured R) (m : ℕ)
    (h : ∀ t > m, negative t x = 0) : Pole m x := by
  obtain ⟨n, f, hf⟩ := presentation x
  by_cases hn : n ≤ m
  · exact Pole.mono (show Pole n x from ⟨f, hf⟩) hn
  have hd : X^(n-m) ∣ f := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [← coeff_X_pow_mul f (n-j) j, show j + (n-j) = n by omega,
      ← negative_eq (n-j) n x f hf]
    exact h _ (by omega)
  obtain ⟨u, hu⟩ := hd
  have hv : IsUnit (inc R (X^(n-m))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (X : PowerSeries R)).pow _
  refine ⟨u, hv.mul_right_inj.mp ?_⟩
  rw [← mul_assoc, ← map_mul, ← pow_add, show n-m+m = n by omega, hf, hu, map_mul]
open ResearchSupport.Defs.Ramanujan.C3.Disc
open PowerSeries

private theorem annStep (C d n q D : ℕ) (hq : 2 ≤ q) (hn : 0 < n)
    (hd : 8*d*C ≤ D) :
    D*(n/q+1) + d*(2*(C*(n+1))) ≤ D*(n+1) := by
  have hdiv : n/q ≤ n/2 := Nat.div_le_div_left hq (by decide)
  have he : n+1 ≤ 4*(n-n/q) := by omega
  calc
    _ ≤ D*(n/q+1) + d*(2*(C*(4*(n-n/q)))) := by gcongr
    _ = D*(n/q+1) + 8*d*C*(n-n/q) := by ring
    _ ≤ D*(n/q+1) + D*(n-n/q) := by gcongr
    _ = _ := by rw [← mul_add,show n/q+1+(n-n/q)=n+1 by omega]

section
variable {R : Type} [CommRing R] {I : Ideal R} {k : Type} [Field k] [Algebra k R]
  {H : Type} [CommRing H] [HopfAlgebra k⟦X⟧ H] {l d : ℕ}
  (ρ : DiscRepresentation k H l) [Fintype k]
  {a b : ∀ n : ℕ, Fin d → level I k H n}
  {x : ∀ n : ℕ, Fin (d+1) → level I k H n}

theorem annGrowth {C : ℕ}
    (ha : ∀ n i, Both (C*(n+1)) (inMatrix ρ a n i))
    (hb : ∀ n i, Both (C*(n+1)) (inMatrix ρ b n i))
    (hc : Coherent I k H x)
    (hx : ∀ n, IsChainQuasi (twist I k H n) (a n) (b n) (x n)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n i, Both (D*(n+1)) (inMatrix ρ x n i) := by
  have hcomm (n : ℕ) : CommutesAlong (inMatrix ρ a n) (inMatrix ρ b n) (inMatrix ρ x n) := by
    intro i
    have he := congrArg (ρ.act _) ((hx n).1 i)
    rw [map_mul,map_mul] at he
    exact he
  obtain ⟨m,hm⟩ := uniform_bound (inMatrix ρ x 0)
  let D := m + 8*d*C + 1
  refine ⟨D,by unfold D; omega,?_⟩
  have hq : 2 ≤ Fintype.card k := Fintype.one_lt_card
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    by_cases hn : n = 0
    · subst n
      apply (hm i).mono
      simp [D]
      omega
    have lt := Nat.div_lt_self (show 0 < n by omega) (show 1 < Fintype.card k from hq)
    have hlast : Both (D*(n/Fintype.card k+1)) (inMatrix ρ x n (Fin.last d)) := by
      rw [end_matrix ρ hc hx n]
      exact Both.change k (ih _ lt 0) _
    exact (backwards (hcomm n) (ha n) (hb n) hlast i).mono
      (annStep C d n _ D hq (by omega) (by unfold D; omega))

end
open ResearchSupport.Defs.Ramanujan.C3.Disc
theorem Conjectures.GeneralizedRamanujan.ShtukaAnnulusRigidity : (by
  classical
  exact ∀ (k : Type) [Field k] [Fintype k] (R : Type) [CommRing R] [Algebra k R] (H : Type) [CommRing H] [HopfAlgebra (PowerSeries k) H] (I : Ideal R) [IsAdicComplete I R] (d l : ℕ) (ρ : ResearchSupport.Defs.Ramanujan.C3.Disc.DiscRepresentation k H l), let M := ρ.act H (WithConv.toConv (AlgHom.id _ _)); Algebra.adjoin (PowerSeries k) {h : H | ∃ (b : Bool) (u v : Fin l), h = (if b then (M⁻¹).val u v else M.val u v)} = ⊤ → let P := fun (m : ℕ) (z : ∀ n : ℕ, Fin m → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n) => ∀ i h, ∃ u : ℕ → R, (∀ t n, Ideal.Quotient.mk (I^(n+1)) (u t) = ResearchSupport.Defs.Ramanujan.C3.Disc.negative t ((z n i).ofConv h)) ∧ ∃ q : ℕ, 0 < q ∧ ∀ N : ℕ, ∃ L : ℕ, ∀ t ≥ L, u t ∈ I^(t/q+N); ∀ (a b : ∀ n : ℕ, Fin d → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n), ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H a → ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H b → P d a → P d b → ∀ y : Fin (d+1) → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H 0, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.twist I k H 0) (a 0) (b 0) y → ∃! x : ∀ n, Fin (d+1) → ResearchSupport.Defs.Ramanujan.C3.Disc.level I k H n, ResearchSupport.Defs.Ramanujan.C3.Disc.Coherent I k H x ∧ x 0 = y ∧ (∀ n, ResearchSupport.Defs.Ramanujan.C3.Disc.IsChainQuasi (ResearchSupport.Defs.Ramanujan.C3.Disc.twist I k H n) (a n) (b n) (x n)) ∧ P (d+1) x) := by
  classical
  intro k _ _ R _ _ H _ _ I _ d l ρ M hM P a b ca cb ha hb y hy
  have bounds (z : ∀ n, Fin d → level I k H n) (hz : P d z) :
      ∃ C, ∀ n i, Both (C*(n+1)) (inMatrix ρ z n i) := by
    let h := fun p : Fin d × Bool × Fin l × Fin l =>
      if p.2.1 then (M⁻¹).val p.2.2.1 p.2.2.2 else M.val p.2.2.1 p.2.2.2
    obtain ⟨C,hC⟩ := finite_bound (fun (p : Fin d × Bool × Fin l × Fin l) (C : ℕ) => ∀ n, Pole (C*(n+1)) ((z n p.1).ofConv (h p)))
      (fun p _ _ e he n => (he n).mono (Nat.mul_le_mul_right _ e)) (by
        intro p
        obtain ⟨u,hu,q,hq,hv⟩ := hz p.1 (h p)
        obtain ⟨L,hL⟩ := hv 0
        refine ⟨L+q,fun n => annPole _ _ ?_⟩
        intro t ht
        rw [← hu, Ideal.Quotient.eq_zero_iff_mem]
        have ht' : L ≤ t := by nlinarith
        have hd : n+1 ≤ t/q := (Nat.le_div_iff_mul_le hq).mpr (by nlinarith)
        exact Ideal.pow_le_pow_right (show n+1 ≤ t/q+0 by omega) (hL t ht'))
    refine ⟨C,fun n i => ?_⟩
    have e : inMatrix ρ z n i = Matrix.GeneralLinearGroup.map (z n i).ofConv.toRingHom M :=
      ρ.natural (z n i).ofConv (WithConv.toConv (AlgHom.id _ _))
    unfold Both
    rw [e, ← map_inv]
    exact ⟨fun u v => hC (i,false,u,v) n, fun u v => hC (i,true,u,v) n⟩
  obtain ⟨A,hA⟩ := bounds a ha
  obtain ⟨B,hB⟩ := bounds b hb
  obtain ⟨x,⟨hc,he,hx⟩,hu⟩ := lift_chain_tower ca cb hy
  obtain ⟨D,_,hp⟩ := annGrowth ρ (a:=a) (b:=b) (x:=x) (C:=A+B)
    (fun n i => (hA n i).mono (Nat.mul_le_mul_right _ (Nat.le_add_right A B)))
    (fun n i => (hB n i).mono (Nat.mul_le_mul_right _ (Nat.le_add_left B A))) hc hx
  refine ⟨x,⟨hc,he,hx,?_⟩,?_⟩
  · intro i h
    have growth : ∃ E, ∀ n, Pole (E*(n+1)) ((x n i).ofConv h) := by
      have hh : h ∈ Algebra.adjoin (PowerSeries k)
          {z : H | ∃ (e : Bool) (u v : Fin l), z = (if e then (M⁻¹).val u v else M.val u v)} := by
        rw [hM]; trivial
      induction hh using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨e,u,v,rfl⟩ := hz
        refine ⟨D,fun n => ?_⟩
        have hnat : inMatrix ρ x n i =
            Matrix.GeneralLinearGroup.map (x n i).ofConv.toRingHom M :=
          ρ.natural (x n i).ofConv (WithConv.toConv (AlgHom.id _ _))
        have hh := hp n i
        rw [hnat] at hh
        cases e with
        | false => exact hh.1 u v
        | true =>
          have hi := hh.2
          rw [← map_inv] at hi
          exact hi u v
      | algebraMap r =>
        refine ⟨0,fun n => ?_⟩
        rw [zero_mul, AlgHom.commutes]
        refine ⟨algebraMap (PowerSeries k) (PowerSeries (Thick I n)) r,?_⟩
        rw [pow_zero, map_one, one_mul]
        exact ((inclusion k (Thick I n)).commutes r).symm
      | add p q _ _ hp hq =>
        obtain ⟨u,hu⟩ := hp
        obtain ⟨v,hv⟩ := hq
        refine ⟨u+v,fun n => ?_⟩
        rw [map_add,add_mul]
        exact ((hu n).mono (Nat.le_add_right _ _)).add ((hv n).mono (Nat.le_add_left _ _))
      | mul p q _ _ hp hq =>
        obtain ⟨u,hu⟩ := hp
        obtain ⟨v,hv⟩ := hq
        refine ⟨u+v,fun n => ?_⟩
        rw [map_mul,add_mul]
        exact (hu n).mul (hv n)
    obtain ⟨E,hE⟩ := growth
    have hec : CompatibleEntry I k (fun n => (x n i).ofConv h) := by
      intro m n e
      exact congrArg (fun z : level I k H m => z.ofConv h) (hc e i)
    obtain ⟨u,⟨hu',hv⟩,_⟩ := decay I k _ hec hE
    refine ⟨u,hu',E+1,by omega,fun N => ⟨(E+1)*(E*N+1),fun t ht => ?_⟩⟩
    simpa using hv.2 1 (E+1) (by omega) N t ht
  · rintro z ⟨hz,h0,hq,_⟩
    exact hu z ⟨hz,h0,hq⟩
