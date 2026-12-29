import Conjectures.LanglandsBridges.TenParameterContactChart.CritPoint
import Conjectures.LanglandsBridges.TenParameterContactChart.CritSpan

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Crit

private theorem separate {m n : ℕ} {S : Type} [CommRing S] (o : Fin 8 → S)
    (u : Fin n → S) (D : Matrix (Fin 8) (Fin n) S) {p q : Fin m → Prop}
    (h : ∀ i, p i ↔ q i) :
    ((∀ a : Fin n → S, (∑ j, u j * a j) = 0) ∧ o + D.mulVec u = 0 ∧ ∀ i, p i) ↔
      o = 0 ∧ u = 0 ∧ ∀ i, q i := by
  constructor
  · rintro ⟨ha,ho,hp⟩
    have hu : u = 0 := by
      funext i
      simpa [Pi.single_apply,mul_ite] using ha (Pi.single i 1)
    rw [hu,Matrix.mulVec_zero,add_zero] at ho
    exact ⟨ho,hu,fun i => (h i).mp (hp i)⟩
  rintro ⟨rfl,rfl,hq⟩
  exact ⟨by simp,by simp,fun i => (h i).mpr (hq i)⟩

-- The normal form implies both the critical-equation comparison and
-- generation of the simultaneous quotient over every test algebra.
theorem finish (R : Type) [CommRing R] (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R))
    (wt : I → ℕ) (H : A R) (f g : I → A R) (σ : (Fin 2 ⊕ Fin 55) ≃ Fin 57)
    (c : Fin 10 → Fin 128) (r s : R) (M : Matrix (Fin 55) (Fin 55) R)
    (hf : weight wt f) (hg : weight wt g) (hr : IsUnit r) (hs : IsUnit s)
    (hM : IsUnit M.det) (hMs : M.transpose = M)
    (hfg : ∀ i, bind₁ f (g i) = X i ∧ bind₁ g (f i) = X i)
    (hH : H = quad M (tail f σ) + poly (C r) (C s) (pars f c) (first f σ) (second f σ)) :
    let q := fun j => f (Sum.inl (c j))
    let x := f (Sum.inr (σ (Sum.inl 0)))
    let y := f (Sum.inr (σ (Sum.inl 1)))
    let U := fun j => f (Sum.inr (σ (Sum.inr j)))
    ∀ (S : Type) [CommRing S] [Algebra R S] (m n : ℕ), 0 < m →
      ∀ (h l : Fin m → I → S) (z : Fin m → S) (o : Fin 8 → S)
        (u : Fin n → S) (D : Matrix (Fin 8) (Fin n) S),
        let E := fun (i : Fin m) (P : A R) => MvPolynomial.aeval (h i) P
        let grad := fun i j => E i (MvPolynomial.pderiv (Sum.inr j) H)
        let dt := fun (i : Fin m) (P : A R) =>
          ∑ j, l i j * E i (MvPolynomial.pderiv j P)
        let J := Fin m ⊕ Fin m
        let T := MvPolynomial J S
        let t : J → T := MvPolynomial.X
        let P := fun i : Fin m =>
          poly (MvPolynomial.C (algebraMap R S r)) (MvPolynomial.C (algebraMap R S s))
            (fun j => MvPolynomial.C (E i (q j))) (t (Sum.inl i)) (t (Sum.inr i))
        let dx := fun i => MvPolynomial.pderiv (Sum.inl i) (P i)
        let dy := fun i => MvPolynomial.pderiv (Sum.inr i) (P i)
        let dp := fun i : Fin m => poly 0 0
          (fun j => MvPolynomial.C (dt i (q j))) (t (Sum.inl i)) (t (Sum.inr i))
        let val : T → S := MvPolynomial.eval (Sum.elim (fun i => E i x) (fun i => E i y))
        ((∀ a : Fin n → S, (∑ j, u j * a j) = 0) ∧ o + D.mulVec u = 0 ∧
          (∀ i, E i H = 0 ∧ (∀ j, z i * grad i j = 0) ∧ z i * dt i H = 0) ↔
          o = 0 ∧ u = 0 ∧ ∀ i, E i H = 0 ∧ (∀ j, z i * E i (U j) = 0) ∧
            z i * val (dx i) = 0 ∧ z i * val (dy i) = 0 ∧ z i * val (dp i) = 0 ∧
            (IsUnit (z i) → val (P i) = 0)) ∧
        let K := Ideal.span
          ({p : T | ∃ i, p = P i ∨ p = dx i ∨ p = dy i ∨ p = dp i})
        Submodule.span S (Set.range (fun d : Fin m → Fin 4 × Fin 3 =>
          Ideal.Quotient.mk K (∏ i, ((t (Sum.inl i)) ^ (d i).1.val *
            (t (Sum.inr i)) ^ (d i).2.val)))) = ⊤ := by
  intro q x y U S _ _ m n _ h l z o u D E grad deriv J T t P dx dy dp val
  have h2 : IsUnit (2 : S) := by
    simpa [map_ofNat] using (hR 2 (by decide)).map (algebraMap R S)
  have h5 : IsUnit (5 : S) := by
    simpa [map_ofNat] using (hR 5 (by decide)).map (algebraMap R S)
  let r' := algebraMap R S r
  let s' := algebraMap R S s
  let Q := fun i j => E i (q j)
  let Xv := fun i => E i x
  let Yv := fun i => E i y
  constructor
  · apply separate
    intro i
    have hp : val (P i) = poly r' s' (Q i) (Xv i) (Yv i) :=
      eval_family r' s' Q Xv Yv i
    have hx : val (dx i) = Dx r' (Q i) (Xv i) (Yv i) :=
      eval_dx r' s' Q Xv Yv i
    have hy : val (dy i) = Dy s' (Q i) (Xv i) (Yv i) :=
      eval_dy r' s' Q Xv Yv i
    have hd : val (dp i) = poly 0 0 (fun j => deriv i (q j)) (Xv i) (Yv i) := by
      simp [val,dp,map_poly,t,Xv,Yv]
    rw [hp,hx,hy,hd]
    exact point (h i) (l i) (z i) h2 σ c r s M hf hg hM hMs hfg hH
  intro K
  exact quotient_span r' s' Q h5 (hr.map (algebraMap R S)) (hs.map (algebraMap R S)) K
    (fun i => Ideal.subset_span ⟨i,Or.inl rfl⟩)
    (fun i => Ideal.subset_span ⟨i,Or.inr (Or.inl rfl)⟩)

end TC.Crit
