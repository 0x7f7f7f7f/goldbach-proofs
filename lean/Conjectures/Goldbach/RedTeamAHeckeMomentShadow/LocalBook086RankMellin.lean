import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook085EulerFacts
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book086RankMellin.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- RankMellin.OrbitSum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
lemma orbit_period (o : Orbit B α ι) (hs : Step H α) (s x : ℝ) (i : ι) (l : Grid h) :
    periodTerm H s (B (grid (o.e (i,l)).val)) x =
      ∫ r in box h, atom H s (o.v i) x (r+grid l) := by
  simp only [periodTerm,atom,pulse,o.eval,quad_stretch hs,map_add]
lemma orbit_slices (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α)
    (hc : 0 < c) (hj : Jac H c) (hs' : 0 < s) (i : ι) :
    HasSum (fun l : Grid h => ∫ x, periodTerm H s (B (grid (o.e (i,l)).val)) x)
      (c * fullGamma d s * productNorm (o.v i) ^ (-s)) := by
  obtain ⟨hi,he⟩ := atom_eval hs.balanced hc hj hs' (o.regular hb hs i)
  simp_rw [orbit_period o hs,← he]
  exact double_tiles hi
def total (B : Frame d) (H : Space h →L[ℝ] Space d) (s x : ℝ) :=
  exp (d*s*x) * (avg B H (exp x) - vol h)
theorem orbit_sum (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α)
    (hc : 0 < c) (hj : Jac H c) (hs' : 0 < s) (hi : Integrable (total B H s)) :
    HasSum (fun i : ι => c * fullGamma d s * productNorm (o.v i) ^ (-s))
      (∫ x, total B H s x) := by
  have ha := sum_integral (F:=fun n : Nonzero d => periodTerm H s (B (grid n.val)))
    (fun _ => term_cont ..) (fun _ => term_nn H s _) hi (sum_r B H s)
  exact (o.e.hasSum_iff.mpr ha).prod_fiberwise (orbit_slices o hb hs hc hj hs')
theorem orbit_expansion (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α)
    (hc : 0 < c) (hj : Jac H c) (hs' : 0 < s)
    (hm : HasMellin (fun t => (avg B H t:ℂ) - vol h) (d*(s:ℂ)) z) :
    HasSum (fun i : ι => (productNorm (o.v i) : ℂ) ^ (-(s:ℂ))) (z / c / fullGamma d s) := by
  have he : HasMellin (fun t => ((avg B H t - vol h:ℝ):ℂ)) ((d*s:ℝ):ℂ) z := by
    push_cast
    exact hm
  obtain ⟨hi,hz⟩ := Four.mellin_log _ _ he
  have hu := Complex.hasSum_ofReal.mpr (orbit_sum o hb hs hc hj hs' hi)
  change ((∫ x, total B H s x : ℝ):ℂ) = z at hz
  rw [hz] at hu
  rw [div_div,← Complex.ofReal_mul]
  refine (hu.div_const ((c * fullGamma d s:ℝ):ℂ)).congr_fun fun i => ?_
  have hg := Complex.ofReal_ne_zero.mpr (mul_pos hc (gamma_pos hs' d)).ne'
  rw [Complex.ofReal_mul,mul_div_cancel_left₀ _ hg,
    Complex.ofReal_cpow (product_pos (o.regular hb hs i)).le,Complex.ofReal_neg]
end GLPrime.Lattice
end
end

-- RankMellin.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open GLPrime.Four (Regular)
def Reflects (d : ℕ) (w : ι → ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (κ : Type) (_ : Countable κ) (w' : κ → ℝ) (c : ℝ),
    Regular F ∧ 0 < c ∧ (∀ j, 0 < w' j) ∧
    (∀ s : ℝ, 1 < s → HasSum (fun i => (w i:ℂ)^(-(s:ℂ))) (F s / fullGamma d s)) ∧
    (∀ s : ℝ, 1 < s → HasSum (fun j => (c:ℂ)*(w' j:ℂ)^(-(s:ℂ)))
      (F (1-s) / fullGamma d s))
lemma pair_regular (P : WeakFEPair ℂ) (hdim : 0 < d) (hk : P.k = d) (a : ℝ) :
    Regular fun z => P.Λ (d*z) / a := by
  intro z hz hz'
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hdim.ne'
  have hu : d*z ≠ P.k := by
    rw [hk]
    push_cast
    exact fun he => hz' (mul_left_cancel₀ hn (he.trans (mul_one _).symm))
  exact ((P.differentiableAt_Λ (.inl (mul_ne_zero hn hz)) (.inl hu)).comp z
    (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => d*s) z)).div_const _
theorem orbit_reflects (o : Orbit B α ι) (hb : Stable B α) (hs : Step H α) (hdim : 0 < d) :
    Reflects d (fun i => productNorm (o.v i)) := by
  obtain ⟨D,hd⟩ := dual B
  obtain ⟨c,hc,hm⟩ := mass_exists B
  obtain ⟨a,ha,hj⟩ := hs.jac
  obtain ⟨b,hb',hj'⟩ := hs.opposite.jac
  let P := pair hs.balanced hd hdim hc hm
  let E := (hb.dual hd).orbit hs.opposite
  refine ⟨_,Section D hs.opposite,E.countable,fun j => productNorm (E.v j),c*b/a,
    pair_regular P hdim rfl a,by positivity,
    fun j => product_pos (E.regular (hb.dual hd) hs.opposite j),fun s hσ => ?_,fun s hσ => ?_⟩
  · have hl : P.k < (d*(s:ℂ)).re := by
      change (d:ℝ) < (d*(s:ℂ)).re
      simpa using lt_mul_of_one_lt_right (Nat.cast_pos.mpr hdim : 0 < (d:ℝ)) hσ
    exact orbit_expansion o hb hs ha hj (by linarith : 0 < s) (P.hasMellin hl)
  · have hl : P.symm.k < (d*(s:ℂ)).re := by
      change (d:ℝ) < (d*(s:ℂ)).re
      simpa using lt_mul_of_one_lt_right (Nat.cast_pos.mpr hdim : 0 < (d:ℝ)) hσ
    have ht := orbit_expansion E (hb.dual hd) hs.opposite hb' hj' (by linarith : 0 < s)
      (P.symm.hasMellin hl)
    rw [show d*(1-(s:ℂ)) = P.k-d*s by change _ = ((d:ℝ):ℂ)-d*s;push_cast;ring,
      P.functional_equation,smul_eq_mul]
    convert HasSum.mul_left ((c*b/a:ℝ):ℂ) ht using 1
    symm
    have hbn : (b:ℂ) ≠ 0 := by exact_mod_cast hb'.ne'
    change _ = c * P.symm.Λ (d*s) / a / fullGamma d s
    push_cast
    simp only [div_eq_mul_inv]
    have hh := mul_inv_cancel₀ hbn
    linear_combination (c:ℂ) * (a:ℂ)⁻¹ * P.symm.Λ (d*s) * (fullGamma d s:ℂ)⁻¹ * hh
end GLPrime.Lattice
end
end

-- FullField.Places
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
abbrev Places (K : Type) [Field K] (d : ℕ) := Fin d ≃ InfinitePlace K
lemma has_places (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    Nonempty (Places K (nrComplexPlaces K)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_fin,card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add]
omit [IsTotallyComplex K] in
lemma dim_pos (e : Places K d) : 0 < d := by
  rw [← Fintype.card_fin d,Fintype.card_congr e];exact Fintype.card_pos
variable (e : Places K d)
def toPlane : mixedSpace K ≃ₗ[ℝ] Plane d where
  toFun y := WithLp.toLp 2 fun i => y.2 ⟨e i,IsTotallyComplex.isComplex _⟩
  invFun v := (0,fun w => v (e.symm w.val))
  map_add' y z := by ext i; rfl
  map_smul' r y := by ext i; rfl
  left_inv y := by
    apply Prod.ext
    · ext w
      exact (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.val) w.property).elim
    · ext w
      simp
  right_inv v := by ext i; simp
def embed (e : Places K d) (x : K) : Plane d := toPlane e (mixedEmbedding K x)
omit [NumberField K] in
lemma embed_coord (x : K) (j : Fin d) : embed e x j = (e j).embedding x :=
  mixedEmbedding_apply_isComplex K x ⟨e j,IsTotallyComplex.isComplex _⟩
lemma embed_injective : Function.Injective (embed e) :=
  (toPlane e).injective.comp (mixedEmbedding_injective K)
omit [NumberField K] in
lemma embed_zero : embed e 0 = 0 := by simp [embed]
lemma embed_abs (x : K) : productNorm (embed e x) = (↑|Algebra.norm ℚ x| : ℝ) := by
  rw [← prod_eq_abs_norm,← e.prod_comp]
  simp [productNorm,embed_coord,norm_embedding_eq]
lemma embed_ideal (x : 𝓞 K) :
    productNorm (embed e x.val) = (Ideal.absNorm (Ideal.span {x}):ℝ) := by
  rw [embed_abs,Ideal.absNorm_span_singleton,Nat.cast_natAbs,
    ← Rat.cast_intCast,Int.cast_abs,Algebra.coe_norm_int]
end GLPrime.Lattice
end
end

-- FullField.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
def Model (B : Frame d) (e : Places K d) (J : (Ideal (𝓞 K))⁰) :=
  ∀ v, (∃ n, B (grid n) = v) ↔ ∃ x : 𝓞 K, x ∈ J.val ∧ embed e x.val = v
lemma basis_frame (e : Places K d) (b : Module.Basis (Fin (2*d)) ℝ (mixedSpace K)) :
    ∃ B : Frame d, ∀ v, (∃ n, B (grid n) = v) ↔
      (toPlane e).symm v ∈ Submodule.span ℤ (Set.range b) := by
  let B := (b.equivFun.symm.trans (toPlane e)).toContinuousLinearEquiv
  have he (n : Grid (2*d)) : B (grid n) = toPlane e (∑ i, n i • b i) := by
    change toPlane e (b.equivFun.symm (grid n)) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [grid_val,Int.cast_smul_eq_zsmul]
  refine ⟨B,fun v => ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact exists_congr (fun n => by rw [he,LinearEquiv.eq_symm_apply])
lemma basis_adjust {ι : Type} [Fintype ι] (e : Places K d) (b : Module.Basis ι ℝ (mixedSpace K)) :
    ∃ B : Frame d, ∀ v, (∃ n, B (grid n) = v) ↔
      (toPlane e).symm v ∈ Submodule.span ℤ (Set.range b) := by
  have hr : Fintype.card ι = Fintype.card (Fin (2*d)) := by
    rw [← Module.finrank_eq_card_basis b,(toPlane e).finrank_eq,plane_rank,Fintype.card_fin]
  let f := Fintype.equivOfCardEq hr
  have h : Set.range (b.reindex f) = Set.range b := by
    rw [Module.Basis.coe_reindex,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
  simpa only [h] using basis_frame e (b.reindex f)
lemma lattice_mem (J : (Ideal (𝓞 K))⁰) (x : mixedSpace K) :
    x ∈ idealLattice K (FractionalIdeal.mk0 K J) ↔
      ∃ y : 𝓞 K, y ∈ J.val ∧ mixedEmbedding K y.val = x := by
  rw [mem_idealLattice]
  constructor
  · rintro ⟨y,hy,he⟩
    change y ∈ (FractionalIdeal.mk0 K J).val at hy
    rw [FractionalIdeal.coe_mk0,FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨z,hz,he⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨y.val,?_,he⟩
    change y.val ∈ (FractionalIdeal.mk0 K J).val
    rw [FractionalIdeal.coe_mk0,FractionalIdeal.mem_coeIdeal]
    exact ⟨y,hy,rfl⟩
theorem model_exists (e : Places K d) (J : (Ideal (𝓞 K))⁰) : ∃ B : Frame d, Model B e J := by
  obtain ⟨B,hB⟩ := basis_adjust e (fractionalIdealLatticeBasis K (FractionalIdeal.mk0 K J))
  refine ⟨B,fun v => ?_⟩
  rw [hB,span_idealLatticeBasis,lattice_mem]
  simp_rw [LinearEquiv.eq_symm_apply]
  rfl
end GLPrime.Lattice
end
end

-- FullField.Link
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
abbrev Star (J : (Ideal (𝓞 K))⁰) := {x : 𝓞 K // x ∈ J.val ∧ x ≠ 0}
lemma Model.grid_star (h : Model B e J) (v : Plane d) (hv : v ≠ 0) :
    (∃ n : Nonzero d, B (grid n.val) = v) ↔ ∃ x : Star J, embed e x.val.val = v := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨x,hx,he⟩ := (h v).mp ⟨_,hn⟩
    refine ⟨⟨x,hx,?_⟩,he⟩
    rintro rfl
    exact hv (he.symm.trans (embed_zero e))
  · rintro ⟨x,hx⟩
    obtain ⟨n,hn⟩ := (h v).mpr ⟨_,x.property.1,hx⟩
    refine ⟨⟨n,?_⟩,hn⟩
    rintro rfl
    exact hv (by simpa using hn.symm)
lemma Model.link (h : Model B e J) :
    ∃ f : Star J ≃ Nonzero d, ∀ x, B (grid (f x).val) = embed e x.val.val := by
  have hh (x : Star J) : embed e x.val.val ≠ 0 := by
    rw [← embed_zero e]
    exact fun he => x.property.2 (RingOfIntegers.coe_injective (embed_injective e he))
  choose f hf using fun x => (h.grid_star _ (hh x)).mpr ⟨x,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro x y he
    have hu := (hf x).symm.trans ((congrArg (fun n : Nonzero d => B (grid n.val)) he).trans (hf y))
    exact Subtype.ext (RingOfIntegers.coe_injective (embed_injective e hu))
  · intro n
    have hn : B (grid n.val) ≠ 0 := fun he =>
      n.property (grid_inj (B.injective (he.trans (by simp))))
    obtain ⟨x,hx⟩ := (h.grid_star _ hn).mp ⟨n,rfl⟩
    exact ⟨x,Subtype.ext (grid_inj (B.injective ((hf x).trans hx)))⟩
end GLPrime.Lattice
end
end

-- FullField.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
def unitPow (m : Grid (rank K)) : (𝓞 K)ˣ := ∏ j, (fundSystem K j) ^ (m j)
def unitScale (e : Places K d) (m : Grid (rank K)) (i : Fin d) :=
  (e i).embedding (unitPow m : K)
lemma embed_mul (e : Places K d) (l : Grid (rank K)) (x : 𝓞 K) :
    embed e (↑((unitPow l : (𝓞 K)ˣ).val*x):K) =
      stretch (unitScale e l) (embed e x.val) := by
  ext j
  change embed e ((↑(unitPow l):K)*x.val) j = _
  rw [embed_coord,map_mul,stretch_apply,embed_coord,unitScale]
lemma Model.stable (h : Model B e J) : Stable B (unitScale e) := by
  intro l n
  obtain ⟨x,hx,he⟩ := (h _).mp ⟨n,rfl⟩
  rw [← he]
  exact (h _).mpr ⟨_,J.val.mul_mem_left _ hx,embed_mul e l x⟩
omit [IsTotallyComplex K] in
lemma unitPow_add (m n : Grid (rank K)) :
    unitPow (K:=K) (m + n) = unitPow m * unitPow n := by
  simp only [unitPow,Pi.add_apply,zpow_add,prod_mul_distrib]
omit [IsTotallyComplex K] in
lemma unitScale_mul (e : Places K d) (m n : Grid (rank K)) (i : Fin d) :
    unitScale e (m+n) i = unitScale e m i * unitScale e n i := by
  simp [unitScale,unitPow_add]
def unitAt (p : torsion K × Grid (rank K)) := (p.1.val * unitPow p.2 : (𝓞 K)ˣ)
omit [IsTotallyComplex K] in
lemma unit_bij (K : Type) [Field K] [NumberField K] : Function.Bijective (unitAt (K:=K)) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro x
  obtain ⟨p,hp,hu⟩ := exist_unique_eq_mul_prod K x
  exact ⟨p,hp.symm,fun q hq => hu q hq.symm⟩
end GLPrime.Lattice
end
end

-- FullField.Matrix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
open NumberField.Units (logEmbedding)
def row (w : InfinitePlace K) : Additive ((𝓞 K)ˣ) →+ ℝ where
  toFun x := w.mult * Real.log (w x.toMul)
  map_zero' := by simp
  map_add' x y := by simp [Real.log_mul, mul_add]
def table (e : Places K d) : Space (rank K) →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun r i => ∑ j, r j * row (e i) (Additive.ofMul (fundSystem K j))
      map_add' := fun r t => by ext i; simp [add_mul,sum_add_distrib]
      map_smul' := fun c r => by ext i; simp [mul_sum,mul_assoc] }
lemma table_apply (e : Places K d) (r : Space (rank K)) (i : Fin d) :
    table e r i = ∑ j, r j * row (e i) (Additive.ofMul (fundSystem K j)) := rfl
lemma table_balanced (e : Places K d) : Balanced (table e) := by
  intro x
  simp_rw [table_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [← mul_sum,e.sum_comp (fun w => row w (Additive.ofMul (fundSystem K j)))]
  exact mul_eq_zero_of_right _ (NumberField.Units.sum_mult_mul_log _)
lemma table_inj (e : Places K d) : Function.Injective (table e) := by
  intro x y he
  have h₁ := NumberField.Units.isMaxRank_fundSystem K
  have h₂ := Fintype.linearIndependent_iff.mp h₁ (fun j => x j - y j)
  apply funext
  suffices he' : ∑ j, (x j - y j) • logEmbedding K (Additive.ofMul (fundSystem K j)) = 0 from
    fun j => sub_eq_zero.mp (h₂ he' j)
  ext w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  change ∑ j, (x j - y j) * row w.val (Additive.ofMul (fundSystem K j)) = 0
  obtain ⟨i,hi⟩ := e.surjective w.val
  rw [← hi]
  simp_rw [sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he i)
end GLPrime.Lattice
end
end

-- FullField.Direction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
lemma full_inj (e : Places K d) : Function.Injective (shear (table e)) := by
  intro p q he
  have hu := shear_total (table_balanced e) p
  rw [he,shear_total (table_balanced e)] at hu
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast (dim_pos e).ne'
  have ht := mul_left_cancel₀ hn hu.symm
  refine Prod.ext ht (table_inj e (funext fun i => ?_))
  have hi := congrFun he i
  rw [shear_apply,shear_apply,ht] at hi
  exact add_left_cancel hi
lemma full_bij (e : Places K d) : Function.Bijective (shear (table e)) := by
  refine ⟨full_inj e,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (full_inj e)⟩
  rw [Module.finrank_prod,Module.finrank_self]
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin,
    NumberField.Units.rank, ← Fintype.card_congr e,Fintype.card_fin]
  have := dim_pos e
  omega
lemma table_grid (e : Places K d) (m : Grid (rank K)) (i : Fin d) :
    table e (grid m) i = row (e i) (Additive.ofMul (unitPow m)) := by
  simp only [table_apply,unitPow,ofMul_prod,ofMul_zpow,map_sum,map_zsmul,grid_val,
    zsmul_eq_mul]
lemma unit_norm (e : Places K d) (m : Grid (rank K)) (i : Fin d) :
    ‖unitScale e m i‖^2 = exp (table e (grid m) i) := by
  rw [unitScale,norm_embedding_eq,table_grid]
  change (e i (unitPow m : K))^2 =
    exp ((e i).mult * Real.log (e i (unitPow m : K)))
  have he : (e i).mult = 2 := mult_isComplex ⟨e i,IsTotallyComplex.isComplex _⟩
  rw [he,← Real.log_pow,Real.exp_log (pow_pos (NumberField.Units.pos_at_place _ _) _)]
theorem fundamental (e : Places K d) : Step (table e) (unitScale e) :=
  ⟨table_balanced e,full_bij e,unitScale_mul e,unit_norm e⟩
end GLPrime.Lattice
end
end

-- FullField.Label
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
open GLPrime.Four (Fiber Label rootGen genUnit gen_inj gen_surj generator span_action)
def permute (J : (Ideal (𝓞 K))⁰) : (Label J × Grid (rank K)) ≃ Star J :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.ofBijective unitAt (unit_bij K))).trans (Equiv.ofBijective genUnit ⟨gen_inj,gen_surj⟩))
lemma permute_val (p : Label J) (l : Grid (rank K)) :
    (permute J (p,l)).val = (unitPow l : (𝓞 K)ˣ).val * (rootGen p).val := by
  change (p.2.val.val * (unitPow l : (𝓞 K)ˣ).val) * generator p.1 =
    (unitPow l : (𝓞 K)ˣ).val * (p.2.val.val * generator p.1)
  ring
lemma label_norm (e : Places K d) (p : Label J) :
    productNorm (embed e (rootGen p).val.val) =
      (p.1.val.val.absNorm:ℝ) * J.val.absNorm := by
  rw [embed_ideal,rootGen,span_action,map_mul,Nat.cast_mul]
lemma Model.orbits (h : Model B e J) :
    ∃ o : Orbit B (unitScale e) (Label J), ∀ i : Label J,
    productNorm (o.v i) = (i.1.val.val.absNorm:ℝ) * J.val.absNorm := by
  obtain ⟨f,hf⟩ := h.link
  refine ⟨⟨fun i => embed e (rootGen i).val.val,(permute J).trans f,?_⟩,label_norm e⟩
  intro i l
  rw [Equiv.trans_apply,hf,permute_val]
  exact embed_mul e l _
theorem label_reflects (e : Places K d) (J : (Ideal (𝓞 K))⁰) :
    Reflects d (fun i : Label J => (i.1.val.val.absNorm:ℝ) * J.val.absNorm) := by
  obtain ⟨B,hB⟩ := model_exists e J
  obtain ⟨o,ho⟩ := hB.orbits
  have he := orbit_reflects o hB.stable (fundamental e) (dim_pos e)
  simp_rw [ho] at he
  exact he
end GLPrime.Lattice
end
end

-- FullField.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
variable {ι τ : Type} [Fintype τ] [Nonempty τ] {w : ι → ℝ} {d : ℕ}
  {a c s : ℝ} {z : ℂ}
open Complex
open GLPrime.Four (regular_scale)
lemma drop_scale (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (h : HasSum (fun i : ι × τ => ((w i.1 * a : ℝ):ℂ)^(-(s:ℂ))) (z / fullGamma d s)) :
    HasSum (fun i => (w i:ℂ)^(-(s:ℂ)))
      ((a:ℂ)^(s:ℂ) / Fintype.card τ * z / fullGamma d s) := by
  let t := (Fintype.card τ : ℂ)
  have ht : t ≠ 0 := by unfold t; exact_mod_cast Fintype.card_pos.ne'
  have hf (i : ι) : HasSum (fun _ : τ => ((w i * a : ℝ):ℂ)^(-(s:ℂ)))
      (t * ((w i * a : ℝ):ℂ)^(-(s:ℂ))) := by
    simpa [t,nsmul_eq_mul] using hasSum_fintype (fun _ : τ => ((w i * a : ℝ):ℂ)^(-(s:ℂ)))
  rw [mul_div_assoc _ z]
  refine ((h.prod_fiberwise hf).mul_left ((a:ℂ)^(s:ℂ) / t)).congr_fun fun i => ?_
  have hn : (a:ℂ)^(s:ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr ha.ne'))
  rw [ofReal_mul,mul_cpow_ofReal_nonneg (hw i).le ha.le,cpow_neg (a:ℂ)]
  field_simp
lemma scale_dual (ha : 0 < a) (hw : ∀ i, 0 < w i) (t : ℝ)
    (h : HasSum (fun i => (c:ℂ)*(w i:ℂ)^(-(s:ℂ))) (z / fullGamma d s)) :
    HasSum (fun i => (↑(a*c/t):ℂ) * ((a * w i : ℝ):ℂ)^(-(s:ℂ)))
      ((a:ℂ)^(1-(s:ℂ)) / (t:ℂ) * z / fullGamma d s) := by
  rw [mul_div_assoc _ z]
  refine (h.mul_left ((a:ℂ)^(1-(s:ℂ))/(t:ℂ))).congr_fun fun i => ?_
  rw [ofReal_mul,mul_cpow_ofReal_nonneg ha.le (hw i).le,sub_eq_add_neg,
    cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'),cpow_one,ofReal_div,ofReal_mul]
  ring
theorem Reflects.reduce (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (h : Reflects d (fun i : ι × τ => w i.1 * a)) : Reflects d w := by
  obtain ⟨F,κ,hκ,w',c,hF,hc,hp,hr,hl⟩ := h
  refine ⟨_,κ,hκ,fun j => a*w' j,a*c/(Fintype.card τ : ℝ),
    regular_scale hF ha (Fintype.card τ),by positivity,fun j => mul_pos ha (hp j),
    fun s hσ => drop_scale ha hw (hr s hσ),fun s hσ => ?_⟩
  simpa only [ofReal_natCast] using scale_dual ha hp (Fintype.card τ) (hl s hσ)
end GLPrime.Lattice
end
end

-- FullField.Individual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {e : Places K d} {J : (Ideal (𝓞 K))⁰}
open NumberField.Units (rank torsion fundSystem exist_unique_eq_mul_prod)
open GLPrime.Four (ClassFiber Fiber norm_pos)
lemma single_class (e : Places K d) (J : (Ideal (𝓞 K))⁰) :
    Reflects d (fun i : Fiber J => (i.val.val.absNorm:ℝ)) := by
  let _ : Fintype (torsion K) := Fintype.ofFinite _
  exact Reflects.reduce (τ:=torsion K) (norm_pos J) (fun i => norm_pos i.val)
    (label_reflects e J)
theorem class_reflection (e : Places K d) (C : ClassGroup (𝓞 K)) :
    Reflects d (fun i : ClassFiber C => (i.val.val.absNorm:ℝ)) := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  rw [show C = (ClassGroup.mk0 J)⁻¹ by rw [hJ,inv_inv]]
  exact single_class e J
end GLPrime.Lattice
end
end

-- FullField.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lattice
open MeasureTheory Set GLPrime.GaussGrid
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {d h : ℕ} {i : Fin d} {a b c t s R : ℝ} {w z : ℂ}
variable {B D : Frame d} {m n : Grid (2*d)} {u v : Plane d} {x y : Space (2*d)}
  {r : Space d}
open Real (exp sqrt)
open Asymptotics
variable {H : Space h →L[ℝ] Space d}
variable {α : Grid h → Fin d → ℂ} {l j : Grid h} {ι : Type}
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField
open GLPrime.Four (Regular PositiveSeries class_sum)
theorem complete (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ (F : ℂ → ℂ) (G : ClassGroup (𝓞 K) → ℝ → ℂ),
      Regular F ∧ (∀ C, PositiveSeries (G C)) ∧
      ∀ s : ℝ, 1 < s → F s = (fullGamma (nrComplexPlaces K) s:ℂ) * zetaReal K s ∧
        F (1-s) = (fullGamma (nrComplexPlaces K) s:ℂ) * ∑ C, G C s := by
  obtain ⟨e⟩ := has_places K
  have hr := class_reflection e
  unfold Reflects at hr
  choose P ι hι w c hP hc hw hp hd using hr
  refine ⟨fun z => ∑ C, P C z,fun C s => P C (1-s)/fullGamma (nrComplexPlaces K) s,?_,
    fun C => ⟨ι C,hι C,w C,c C,hc C,hw C,hd C⟩,fun s hs => ?_⟩
  · intro z hz hz'
    exact DifferentiableAt.fun_sum (fun C _ => hP C z hz hz')
  · have hn := Complex.ofReal_ne_zero.mpr (gamma_pos (show 0 < s by linarith) (nrComplexPlaces K)).ne'
    have hu : (∑ C, P C s / fullGamma (nrComplexPlaces K) s) = zetaReal K s := by
      refine class_sum hs _ (fun C => ?_)
      simpa only [Complex.ofReal_natCast] using hp C s hs
    constructor
    · rw [← hu,← sum_div,mul_div_cancel₀ _ hn]
    · rw [← sum_div,mul_div_cancel₀ _ hn]
end GLPrime.Lattice
end
end

-- FullField.Exclusion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GammaMatch
open NumberField Complex DirichletRay
lemma gamma_power (d : ℕ) (x : ℝ) : (Lattice.fullGamma d x:ℂ) = factor x ^ d := by
  rw [Lattice.fullGamma,ofReal_pow,ofReal_mul,ofReal_cpow Real.pi_pos.le,ofReal_neg,
    ← Gamma_ofReal,factor]
theorem universal : Universal := by
  intro K _ _ _
  obtain ⟨F,G,hF,hG,h⟩ := Lattice.complete K
  refine ⟨F,fun s => ∑ C, G C s,hF,Expansion.sum _ (fun C _ => positive_expansion (hG C)),
    fun x hx => ?_⟩
  simpa only [gamma_power] using h x hx
open New GLPrime.PlaceTheory GLPrime.Harmonic
variable {N k ℓ m : ℕ} [Fact ℓ.Prime] {c : GQ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
theorem infinite_ratio (hf : OGP.Form N k χ a) (T : Table ℓ c k a)
    (hc : IsComplexConj c) : UnboundedRatio T.ρ :=
  unbounded universal hf T hc
end GLPrime.GammaMatch
end
end

end DeltaShadowAngles
