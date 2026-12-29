import Conjectures.LanglandsBridges.TenParameterContactChart.Compose
import Conjectures.LanglandsBridges.TenParameterContactChart.Independence
import Conjectures.LanglandsBridges.TenParameterContactChart.PrepareParams

noncomputable section
open scoped Classical
open MvPolynomial

namespace TC

theorem normal_solution (R : Type) [CommRing R] (hR : ∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R))
    (wt : I → ℕ) (hw : ∀ i, 0 < wt i) (hx : wt xi = 6) (hy : wt yi = 10)
    (H : A R) (hh : Hom wt H 0 30) (hu : IsUnit (Split.hess tail H).det)
    (c : Fin 10 → Fin 128) (hi : Function.Injective c)
    (hc : ∀ j, wt (.inl (c j)) + 6 * a j + 10 * b j = 30)
    (hsec : ∃ ρ : I → A R, (∀ i, ρ (.inl i) = 0) ∧ ρ xi = X xi ∧ ρ yi = X yi ∧
      (∀ j, bind₁ ρ (pderiv (tail j) H) = 0) ∧
      bind₁ ρ H = -(X xi)^5 + X yi^3 ∧
      ∀ j : Fin 10, ∃ u : R, IsUnit u ∧
        bind₁ ρ (pderiv (.inl (c j)) H) = C u * X xi ^ a j * X yi ^ b j) :
    Normal wt H := by
  have h2 : IsUnit (2 : R) := by simpa using hR 2 (by decide)
  obtain ⟨P,F,G,M,hP,hm,hsym,hfix,hF,hG,hFG,hH⟩ :=
    Split.split_chart h2 tail_injective hw hh hu
  obtain ⟨ρ,hd,hx',hy',hρ,hv,hr⟩ := hsec
  obtain ⟨ht,he,hzero,hder⟩ := residual_spec hP hh hd hx' hy' hρ
  obtain ⟨s,q,hs,hsf,hq,hqf,hpoly⟩ :=
    Prepare.exists_poly R hR wt hw hx hy _ ht he (hzero.trans hv)
  have hj : ∀ j, IsUnit ((q j).coeff (Finsupp.single (.inl (c j)) 1)) := by
    apply diagonal_units hc hs hsf hq hqf
    intro j
    rw [← hpoly,hder]
    exact hr j
  obtain ⟨f,g,hf,hg,hfg,hpar,hx'',hy'',htail⟩ :=
    Prepare.params R wt hw hx c hi hc s q hs hsf hq hqf hj
  apply assemble hx hy M hm hsym hfix hF hG hFG hH he c hi hc hf hg hfg htail
  rw [funext hpar,hx'',hy'']
  exact hpoly

end TC
