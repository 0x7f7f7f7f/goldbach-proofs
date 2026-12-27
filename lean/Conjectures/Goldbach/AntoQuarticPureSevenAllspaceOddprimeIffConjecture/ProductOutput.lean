import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.UniqueFactor
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.EndpointLoss
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ActualPairs
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.SievePrelim

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the pure quartic seven development of the Goldbach mini-fleet
-- in gb_agoc_cayley_eis_twin_acct1.
-- Adapted from @dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture
-- (2e79e8c715). Source notices for Seven and Twenty are retained.

section

/-! Interface between the product sampling law and the spectral argument. -/

open Filter Finset
open scoped Classical
noncomputable section

namespace Quartic7.Semi
open Orders

structure Output (t d : ℝ) (Ω : Set Space) (R T : ℕ) (ζ τ C K : ℝ)
    {M : Level} [Fintype (Residue.Ring M)] (x : Residue.Ring M)
    (N : ℕ) [NeZero N] : Prop where
  nonempty : (indices M T).Nonempty
  test : Extreme.Test R M T ζ τ C x (law N t d Ω T x)
  norm : (∑ y, ‖law N t d Ω T x y‖) = 1
  re : (∑ y, (law N t d Ω T x y).re) = 1
  pair : ∀ i ∈ indices M T, Sparse.Pair t K T (left t d i) (right t Ω T x i)
  rep : ∀ i ∈ indices M T, ∃ A B : ℝ,
    (T:ℝ)^(0.4:ℝ) ≤ A ∧ (T:ℝ)^(0.4:ℝ) ≤ B ∧ A*B = T ∧
    ∃ r s : Residue.Ring M, IsUnit r ∧ IsUnit s ∧ r*s = x ∧
      left t d i = primes t (cube d) A M r ∧ right t Ω T x i = primes t Ω B M s

def SupplyResult (t d : ℝ) (Ω : Set Space) (C : ℝ) : Prop :=
  ∀ τ ∈ Set.Ioc (0:ℝ) (1/10000), ∀ ζ ∈ Set.Ioo (0:ℝ) 4,
    ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
    ∃ K : ℝ, 0 < K ∧ ∀ [NeZero (mainModulus R)]
      [Fintype (Residue.Ring (mainModulus R))] [DecidableEq (Residue.Ring (mainModulus R))],
      ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ x : Residue.Ring (mainModulus R), IsUnit x → Output t d Ω R T ζ τ C K x N

end Quartic7.Semi

end
end

section

/-! The modulus-independent upper bound for each atom in the product distribution. -/

open Real Finset
open scoped Classical
noncomputable section

namespace Quartic7.Semi
open Supply

def price (d : ℝ) (Ω : Set Space) := 100*density / common d Ω ^ 2

variable {t d K : ℝ} {Ω : Set Space} {M : Level} {T N : ℕ}

theorem price_pos (h : GoodWindow t d Ω) : 0 < price d Ω :=
  div_pos (mul_pos (by norm_num) density_pos) (sq_pos_of_pos (common_pos h))

private theorem atom_algebra {R X A B L φ D c a b j : ℝ}
    (hR : 0 < R) (hφ : 0 < φ) (hL : 0 < L) (hD : 0 < D) (hc : 0 < c)
    (hX : 0 < X) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) (hj : 0 < j)
    (he : A*B = X) (hm : R*L/X^4 ≤ 2*D/φ)
    (h₁ : c*A^4 ≤ φ*L*a) (h₂ : c*B^4 ≤ φ*L*b)
    (h₃ : L/50*φ ≤ j) :
    (j*a*b)⁻¹ ≤ 100*D/c^2 / R := by
  have h₄ : c^2*X^4 ≤ φ*L*a*(φ*L*b) := by
    rw [← he,mul_pow,sq, mul_mul_mul_comm]
    exact mul_le_mul h₁ h₂ (by
      have hB : 0 < B := pos_of_mul_pos_right (he.symm ▸ hX) hA.le
      positivity) (by positivity)
  have hm' := (div_le_div_iff₀ (pow_pos hX 4) hφ).mp hm
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) hR,one_mul,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (mul_pos hφ hL)
  have hn := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 100*D*a*b*φ*L by positivity)
  linarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg c),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 2*D by positivity),hn]

variable [Fintype (Residue.Ring M)] {x : Residue.Ring M} {i : Index M}

omit [Fintype (Residue.Ring M)] in
theorem companion_unit (hx : IsUnit x) (i : Index M) :
    IsUnit (x * (i.2⁻¹).val) := hx.mul (i.2⁻¹).isUnit

theorem Sizes.fibers (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω)
    (hx : IsUnit x) (hi : i ∈ indices M T) :
    (left t d i).Nonempty ∧ (right t Ω T x i).Nonempty :=
  g.nonempty h (indices_spec g.pos hi) i.2.isUnit (companion_unit hx i)

theorem Sizes.atom_bound (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω) (hm : 0 < M)
    (hx : IsUnit x) (hi : i ∈ indices M T) :
    (((indices M T).card:ℝ) * (left t d i).card * (right t Ω T x i).card)⁻¹ ≤
      price d Ω / (Supply.rate M T * share M T) := by
  have hs := indices_spec g.pos hi
  obtain ⟨ha,hb⟩ := g.fibers h hx hi
  obtain ⟨h₁,h₂⟩ := g.counts hs i.2.isUnit (companion_unit hx i)
  have ht : 1 < (T:ℝ) := by exact_mod_cast g.pos
  refine atom_algebra (mul_pos (rate_pos hm g.pos) (share_pos hm T))
    (by exact_mod_cast phi_pos hm) (log_pos ht) density_pos (common_pos h)
    (zero_lt_one.trans ht) hs.first (by exact_mod_cast card_pos.mpr ha)
    (by exact_mod_cast card_pos.mpr hb) (by exact_mod_cast card_pos.mpr ⟨_,hi⟩)
    hs.mul g.main h₁ h₂ ?_
  rw [indices_card,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (scales_card g.large) (Nat.cast_nonneg _)

theorem Sizes.law_bound (g : Sizes t d Ω M T K) (ht : t^4 = 7)
    (h : GoodWindow t d Ω) (hm : 0 < M) (hx : IsUnit x)
    (hN : 32*T < N) (y : Edge.Grid N) :
    ‖law N t d Ω T x y‖ ≤ price d Ω / (Supply.rate M T * share M T) := by
  by_cases hy : law N t d Ω T x y = 0
  · rw [hy, norm_zero]
    exact (div_pos (price_pos h) (mul_pos (rate_pos hm g.pos) (share_pos hm T))).le
  unfold law at hy ⊢
  obtain ⟨i,hi,a,ha,b,hb,he⟩ := sample_hit hy
  have h₁ := (g.masses (indices_spec g.pos hi) ha hb).2.1
  rw [sample_atom hi ha hb he, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  · exact g.atom_bound h hm hx hi
  intro j hj c hc e he' hh
  have h₂ := (g.masses (indices_spec g.pos hj) hc he').2.2
  exact unique_index ht h g.pos hN hi hj ha hb hc he' (mass_gap g.pos h₁ h₂) (he.trans hh.symm)

theorem Sizes.total (g : Sizes t d Ω M T K) (h : GoodWindow t d Ω) (hx : IsUnit x)
    (N : ℕ) [NeZero N] :
    (∑ y, ‖law N t d Ω T x y‖) = 1 ∧ (∑ y, (law N t d Ω T x y).re) = 1 :=
  sample_total (indices_nonempty M g.large) (fun _ hi => g.fibers h hx hi)

end Quartic7.Semi

end
end

section

/-! From a lower bound for the weights on semiprimes to the complete test law. -/

open Filter Finset
open scoped Classical
noncomputable section

namespace Quartic7.Semi
open Supply Orders

def WeightBound (R T : ℕ) (ζ τ : ℝ) : Prop :=
  ∀ {N : ℕ} [NeZero N], 32*T < N → ∀ a b : Quad, good a → good b →
    (T:ℝ)^(1.60:ℝ) ≤ mass a → mass a ≤ (T:ℝ)^(1.76:ℝ) →
    (T:ℝ)^(2.24:ℝ) ≤ mass b → prod a b ∈ box4 T →
    SievePair.sigma N R T ζ (Edge.reduce N (prod a b)) = (SievePair.density R T ζ)⁻¹ ∧
    1/2 ≤ SievePair.weight N R T ζ (1-τ) (Edge.reduce N (prod a b))

variable {t d K ζ τ : ℝ} {Ω : Set Space} {M : Level} {T R N : ℕ}

theorem Sizes.output (g : Sizes t d Ω M T K) (ht : t^4 = 7)
    (h : GoodWindow t d Ω) (hm : 0 < M) (hw : WeightBound R T ζ τ)
    [Fintype (Residue.Ring M)] {x : Residue.Ring M} (hx : IsUnit x)
    [NeZero N] (hN : 32*T < N) :
    Output t d Ω R T ζ τ (price d Ω) K x N := by
  obtain ⟨hnorm,hre⟩ := g.total h hx N
  refine ⟨indices_nonempty M g.large,⟨g.law_bound ht h hm hx hN,?_⟩,hnorm,hre,?_,?_⟩
  · intro y hy
    unfold law at hy
    obtain ⟨i,hi,a,ha,b,hb,rfl⟩ := sample_hit hy
    obtain ⟨hbox,hx',hn⟩ := inside_index ht h g.pos hi ha hb
    obtain ⟨h₁,h₂,h₃⟩ := g.masses (indices_spec g.pos hi) ha hb
    exact ⟨⟨_,hbox,hx',rfl,hn⟩,hw hN a b (mem_filter.mp ha).2.1
      (mem_filter.mp hb).2.1 h₁ h₂ h₃ hbox⟩
  · intro i hi
    exact g.pair ht h (indices_spec g.pos hi) i.2.isUnit (companion_unit hx i)
  intro i hi
  have hs := indices_spec g.pos hi
  refine ⟨_,_,hs.sizes.1.1,hs.sizes.2.1,hs.mul,_,_,i.2.isUnit,
    companion_unit hx i,?_,rfl,rfl⟩
  rw [mul_left_comm,Units.mul_inv,mul_one]

theorem supply_of_weight (ht : t^4 = 7) (h : GoodWindow t d Ω)
    (hw : ∀ τ ∈ Set.Ioc (0:ℝ) (1/10000), ∀ ζ ∈ Set.Ioo (0:ℝ) 4,
      ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
      ∀ᶠ T : ℕ in atTop, WeightBound R T ζ τ) :
    ∃ C : ℝ, 0 < C ∧ SupplyResult t d Ω C := by
  refine ⟨price d Ω,price_pos h,?_⟩
  intro τ hτ ζ hζ
  filter_upwards [hw τ hτ ζ hζ] with R hR
  intro hl
  have hm := mainModulus_pos R
  obtain ⟨K,hK,hg⟩ := sizes_late ht h hm
  refine ⟨K,hK,?_⟩
  intro _ _ _
  filter_upwards [hg,hR hl] with T g hb N _ hN _ x hx
  exact g.output ht h hm hb hx hN

end Quartic7.Semi

end
end
