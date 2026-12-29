import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SectionSpaces
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DedekindGaps

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LimitingSections in the Goldbach archive (Apache-2.0).

section MoveCompact

/-!
A fixed ultrafilter selects simultaneous limits in every rational
projective space. The normalizing coefficients remain rational.
-/

open Filter Metric
open scoped Topology Classical
noncomputable section
namespace CuspMove

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

private theorem unit_normalizer (p : ℕ) [Fact p.Prime] (a : ι → ℚ) (ha : a ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ ‖fun i => ((t * a i : ℚ) : ℚ_[p])‖ = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hi' : (a i : ℚ_[p]) ≠ 0 := Rat.cast_ne_zero.mpr hi
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(a i : ℚ_[p])‖)
    ⟨i,Finset.mem_univ i⟩
  have hpos := (norm_pos_iff.mpr hi').trans_le (hj i (Finset.mem_univ i))
  have hj' : a j ≠ 0 := fun e => (norm_pos_iff.mp hpos) (by rw [e,Rat.cast_zero])
  refine ⟨(a j)⁻¹,inv_ne_zero hj',le_antisymm ?_ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun k => ?_)
    rw [Rat.cast_mul,Rat.cast_inv,norm_mul,norm_inv,inv_mul_le_iff₀ hpos,mul_one]
    exact hj k (Finset.mem_univ k)
  · have h := norm_le_pi_norm (fun i => (((a j)⁻¹ * a i : ℚ) : ℚ_[p])) j
    simpa only [inv_mul_cancel₀ hj',Rat.cast_one,norm_one] using h

theorem projective_limit (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ)
    (a : ℕ → ι → ℚ) (ha : ∀ n, a n ≠ 0) :
    ∃ (t : ℕ → ℚ) (b : ι → ℚ_[p]), (∀ n, t n ≠ 0) ∧ b ≠ 0 ∧
      ∀ i, Tendsto (fun n => ((t n * a n i : ℚ) : ℚ_[p])) (l : Filter ℕ) (𝓝 (b i)) := by
  choose t ht he using fun n => unit_normalizer p (a n) (ha n)
  let f (n : ℕ) (i : ι) : ℚ_[p] := ↑(t n * a n i)
  let S := sphere (0 : ι → ℚ_[p]) 1
  have hS : S ∈ Ultrafilter.map f l := by
    apply Ultrafilter.mem_map.mpr
    exact Filter.Eventually.of_forall fun n => by
      change f n ∈ sphere 0 1
      rw [mem_sphere,dist_zero_right]
      exact he n
  obtain ⟨b,hb,hb'⟩ := (isCompact_sphere (0 : ι → ℚ_[p]) 1).ultrafilter_le_nhds'
    (Ultrafilter.map f l) hS
  have hne : b ≠ 0 := by
    intro h
    rw [mem_sphere,dist_zero_right,h,norm_zero] at hb
    exact zero_ne_one hb
  exact ⟨t,b,ht,hne,tendsto_pi_nhds.mp (show Tendsto f (l : Filter ℕ) (𝓝 b) from hb')⟩

theorem projective_limit_cp (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ)
    (a : ℕ → ι → ℚ) (ha : ∀ n, a n ≠ 0) :
    ∃ (t : ℕ → ℚ) (b : ι → ℂ_[p]), (∀ n, t n ≠ 0) ∧ b ≠ 0 ∧
      ∀ i, Tendsto (fun n => ((t n * a n i : ℚ) : ℂ_[p])) (l : Filter ℕ) (𝓝 (b i)) := by
  obtain ⟨t,b,ht,hb,h⟩ := projective_limit p l a ha
  let ιp := algebraMap ℚ_[p] ℂ_[p]
  refine ⟨t,fun i => ιp (b i),ht,?_,?_⟩
  · intro he
    apply hb
    funext i
    exact ιp.injective ((congrFun he i).trans (map_zero ιp).symm)
  · intro i
    have hc : Continuous ιp := continuous_algebraMap ℚ_[p] ℂ_[p]
    simpa only [Function.comp_def,map_ratCast] using (hc.tendsto (b i)).comp (h i)

end CuspMove

end
end MoveCompact

section MoveLimit

/-!
A family of subspaces of codimension at most c has a limiting subspace
of codimension at most c. Only rational vectors are used as approximants.
-/

open Filter Module TensorProduct
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {E : Type} [AddCommGroup E] [Module ℚ E] {p : ℕ} [Fact p.Prime]
  {ι : Type*} [Fintype ι] {l : Ultrafilter ℕ}

/-- Evaluation of a rational functional after extension of scalars. -/
def extendLinear (p : ℕ) [Fact p.Prime] (g : E →ₗ[ℚ] ℚ) : ℂ_[p] ⊗[ℚ] E →ₗ[ℂ_[p]] ℂ_[p] :=
  Module.Dual.baseChange ℂ_[p] g

theorem extendLinear_one (g : E →ₗ[ℚ] ℚ) (x : E) :
    extendLinear p g (1 ⊗ₜ[ℚ] x) = (g x : ℂ_[p]) := by
  rw [extendLinear,Module.Dual.baseChange_apply_tmul,Algebra.smul_def,mul_one]
  simp

def Approaches (l : Ultrafilter ℕ) (x : ℕ → E) (z : ℂ_[p] ⊗[ℚ] E) : Prop :=
  ∀ g : E →ₗ[ℚ] ℚ, Tendsto (fun i => (g (x i) : ℂ_[p])) (l : Filter ℕ)
    (𝓝 (extendLinear p g z))

theorem approaches_sum {a : ℕ → ι → ℚ} {b : ι → ℂ_[p]} (v : ι → E)
    (h : ∀ i, Tendsto (fun n => (a n i : ℂ_[p])) (l : Filter ℕ) (𝓝 (b i))) :
    Approaches l (fun n => ∑ i, a n i • v i) (∑ i, b i • ((1 : ℂ_[p]) ⊗ₜ[ℚ] v i)) := by
  intro g
  simp only [map_sum,map_smul,smul_eq_mul,extendLinear_one,Rat.cast_sum,Rat.cast_mul]
  exact tendsto_finsetSum _ (fun i _ => (h i).mul tendsto_const_nhds)

def limitSubspace (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ) (U : ℕ → Submodule ℚ E) :
    Submodule ℂ_[p] (ℂ_[p] ⊗[ℚ] E) :=
  Submodule.span ℂ_[p] {z | ∃ x : ℕ → E, (∀ n, x n ∈ U n) ∧ Approaches l x z}

private theorem dependent_mod [FiniteDimensional ℚ E] (V : Submodule ℚ E) (v : ι → E)
    (h : finrank ℚ E < finrank ℚ V + Fintype.card ι) :
    ∃ a : ι → ℚ, a ≠ 0 ∧ ∑ i, a i • v i ∈ V := by
  have hn : ¬ LinearIndependent ℚ (fun i => V.mkQ (v i)) := by
    intro hi
    have := hi.fintype_card_le_finrank
    have := V.finrank_quotient_add_finrank
    omega
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨a,fun he => hi (congrFun he i),?_⟩
  rw [← Submodule.Quotient.mk_eq_zero]
  change V.mkQ _ = 0
  simp only [map_sum,map_smul,ha]

theorem limit_rank [FiniteDimensional ℚ E] (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ)
    (U : ℕ → Submodule ℚ E) (c : ℕ) (h : ∀ n, finrank ℚ E ≤ finrank ℚ (U n) + c) :
    finrank ℂ_[p] (ℂ_[p] ⊗[ℚ] E) ≤ finrank ℂ_[p] (limitSubspace p l U) + c := by
  let S := limitSubspace p l U
  let v (x : E) := S.mkQ ((1 : ℂ_[p]) ⊗ₜ[ℚ] x)
  have htop : Submodule.span ℂ_[p] (Set.range v) = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    obtain ⟨t,rfl⟩ := S.mkQ_surjective z
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul b x =>
      have hx : v x ∈ Submodule.span ℂ_[p] (Set.range v) := Submodule.subset_span ⟨x,rfl⟩
      have he : b ⊗ₜ[ℚ] x = b • ((1 : ℂ_[p]) ⊗ₜ[ℚ] x) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [he,map_smul]
      exact Submodule.smul_mem _ b hx
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  obtain ⟨κ,w,_,hw,hi⟩ := exists_linearIndependent' ℂ_[p] v
  haveI := hi.finite
  letI := Fintype.ofFinite κ
  have hdim := finrank_span_eq_card hi
  rw [hw,htop,finrank_top] at hdim
  have hb : Fintype.card κ ≤ c := by
    by_contra! hlt
    choose a hne ha using fun n => dependent_mod (U n) w (by have := h n;omega)
    obtain ⟨t,b,_,hb,ht⟩ := projective_limit_cp p l a hne
    have hz : (∑ i, b i • ((1:ℂ_[p]) ⊗ₜ[ℚ] w i)) ∈ S := by
      refine Submodule.subset_span ⟨_,?_,approaches_sum (a := fun n i => t n * a n i) w ht⟩
      intro n
      simpa only [Finset.smul_sum,mul_smul] using (U n).smul_mem (t n) (ha n)
    have hz' := (Submodule.Quotient.mk_eq_zero S).mpr hz
    change S.mkQ _ = 0 at hz'
    rw [map_sum] at hz'
    simp only [map_smul] at hz'
    exact hb (funext (Fintype.linearIndependent_iff.mp hi b hz'))
  have hr := S.finrank_quotient_add_finrank
  change _ ≤ finrank ℂ_[p] S + c
  omega

end CuspMove

end
end MoveLimit

section MoveCoefficient

/-!
Coordinate convergence in a fixed space of rational sections gives
uniform bounds on every Laurent coefficient, including the whole tail.
-/

open Module Filter TensorProduct LaurentSeries
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {A : Type} [CommRing A] [Algebra ℚ A] (e : A →ₐ[ℚ] ℚ⸨X⸩)
  {p : ℕ} [Fact p.Prime] {m : Ultrafilter ℕ}

def extraction (n : ℤ) : A →ₗ[ℚ] ℚ where
  toFun a := (e a).coeff n
  map_add' a b := by rw [map_add,HahnSeries.coeff_add]
  map_smul' q a := by
    rw [Algebra.smul_def,map_mul,e.commutes,LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,RingHom.id_apply,smul_eq_mul]

theorem extract_extended (n : ℤ) (b : ℂ_[p] ⊗[ℚ] A) :
    extendLinear p (extraction e n) b = (extension e ℂ_[p] b).coeff n := by
  induction b using TensorProduct.inductionOn with
  | tmul c a =>
    rw [extendLinear,Module.Dual.baseChange_apply_tmul,extension_tmul,
      HahnSeries.coeff_smul,coeff_mapRingHom,Algebra.smul_def,smul_eq_mul,mul_comm]
    rfl
  | add x y hx hy => rw [map_add,map_add,HahnSeries.coeff_add,hx,hy]

theorem Approaches.coeff {u : ℕ → A} {b : ℂ_[p] ⊗[ℚ] A}
    (h : Approaches m u b) (n : ℤ) :
    Tendsto (fun t => ((e (u t)).coeff n : ℂ_[p])) (m : Filter ℕ)
      (𝓝 ((extension e ℂ_[p] b).coeff n)) := by
  rw [←extract_extended]
  exact h (extraction e n)

theorem Approaches.uniform {U : Submodule ℚ A} [FiniteDimensional ℚ U]
    {u : ℕ → A} {b : ℂ_[p] ⊗[ℚ] A} (h : Approaches m u b) (hu : ∀ t, u t ∈ U)
    (hb : ∀ x : A, ∃ C : ℝ, ∀ n : ℤ, ‖((e x).coeff n : ℂ_[p])‖ ≤ C) :
    ∃ B : ℝ, ∀ᶠ t in (m : Filter ℕ), ∀ n : ℤ, ‖((e (u t)).coeff n : ℂ_[p])‖ ≤ B := by
  let v := Module.finBasis ℚ U
  choose C hC using fun i => hb (v i).val
  choose g hg using fun i => LinearMap.exists_extend (v.coord i)
  let B i := ‖extendLinear p (g i) b‖ + 1
  have hB : ∀ᶠ t in (m : Filter ℕ), ∀ i, ‖(g i (u t) : ℂ_[p])‖ ≤ B i := by
    apply eventually_all.mpr
    intro i
    exact ((h (g i)).norm.eventually (gt_mem_nhds
      (show ‖extendLinear p (g i) b‖ < B i by unfold B; linarith))).mono fun _ h' => le_of_lt h'
  refine ⟨∑ i, B i * C i,?_⟩
  filter_upwards [hB] with t ht n
  have he : ∑ i, g i (u t) • (v i).val = u t := by
    let y : U := ⟨u t,hu t⟩
    have he' (i) : g i (u t) = v.repr y i := LinearMap.congr_fun (hg i) y
    simpa only [he',map_sum,map_smul,Submodule.subtype_apply] using
      congrArg U.subtype (v.sum_repr y)
  change ‖(extraction e n (u t) : ℂ_[p])‖ ≤ _
  conv_lhs => rw [←he]
  simp only [map_sum,map_smul,smul_eq_mul,Rat.cast_sum,Rat.cast_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (ht i) (hC i n) (norm_nonneg _) ((norm_nonneg _).trans (ht i))

end CuspMove

end
end MoveCoefficient

section MoveLeading

/-!
The first nonzero limiting coefficient is precisely the vanishing
order of the limiting section at infinity.
-/

open Module Filter TensorProduct LaurentSeries PowerSeries
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {A : Type} [CommRing A] [Algebra ℚ A] {p : ℕ} [Fact p.Prime]
  {m : Ultrafilter ℕ} {c : ℕ} (C : Chart A c)

def shift {k : Type*} [CommRing k] (n : ℕ) (f : k⸨X⸩) : PowerSeries k :=
  PowerSeries.mk fun i => f.coeff ((i : ℤ) - n)

theorem shift_coeff {k : Type*} [CommRing k] (n : ℕ) (f : k⸨X⸩) (i : ℕ) :
    coeff i (shift n f) = f.coeff ((i : ℤ) - n) := by
  rw [shift,coeff_mk]

theorem shift_identity {k : Type*} [CommRing k] {n : ℕ} {f : k⸨X⸩}
    (h : PrincipalPart.PoleLE f n) :
    (shift n f : k⸨X⸩) = HahnSeries.single (n:ℤ) 1 * f := by
  ext j
  rw [HahnSeries.coeff_single_mul,one_mul]
  rcases lt_or_ge j 0 with hj|hj
  · rw [PowerSeries.coeff_coe,if_pos hj,h _ (by omega)]
  · lift j to ℕ using hj
    rw [coeff_coe_powerSeries,shift_coeff]

def expansion (p : ℕ) [Fact p.Prime] (n : ℕ) (x : A) : PowerSeries ℂ_[p] :=
  shift n (mapRingHom (algebraMap ℚ ℂ_[p]) (C.e x))

theorem expansion_coeff (p : ℕ) [Fact p.Prime] (n : ℕ) (x : A) (i : ℕ) :
    coeff i (expansion C p n x) = ((C.e x).coeff ((i:ℤ)-n) : ℂ_[p]) := by
  rw [expansion,shift_coeff,coeff_mapRingHom]
  simp

theorem leading {n : ℕ} {u : ℕ → A} {b : ℂ_[p] ⊗[ℚ] A} (hb : b ≠ 0)
    (hu : ∀ t, u t ∈ C.U n) (h : Approaches m u b) :
    ∃ (L : ℕ) (F : PowerSeries ℂ_[p]), (L : ℤ) = (n:ℤ) - C.degree b ∧
      (∀ i, Tendsto (fun t => coeff i (expansion C p n (u t))) (m : Filter ℕ)
        (𝓝 (coeff i F))) ∧ (∀ i < L, coeff i F = 0) ∧ coeff L F ≠ 0 := by
  let f := extension C.e ℂ_[p] b
  have hf : f ≠ 0 := (map_ne_zero_iff _ (extension_injective C.e C.injective)).mpr hb
  have hdeg := C.order_nonpos b
  change f.order ≤ 0 at hdeg
  have hl : -(n : ℤ) ≤ f.order := by
    apply (HahnSeries.le_order_iff_forall hf).mpr
    intro z hz
    apply tendsto_nhds_unique (h.coeff C.e z)
    simp only [fun t => C.mem.mp (hu t) z hz,Rat.cast_zero]
    exact tendsto_const_nhds
  let L := ((n : ℤ) + f.order).toNat
  have he : (L : ℤ) - n = f.order := by unfold L;omega
  refine ⟨L,shift n f,?_,?_,?_,?_⟩
  · change (L : ℤ) = (n : ℤ) - (-(f.order)).toNat
    omega
  · intro i
    simp only [expansion_coeff,shift_coeff]
    exact h.coeff C.e _
  · intro i hi
    rw [shift_coeff]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  · rw [shift_coeff,he]
    exact mt HahnSeries.coeff_order_eq_zero.mp hf

end CuspMove

end
end MoveLeading

section MoveVector

/-! Compactness for sections in a fixed finite-dimensional space. -/

open Filter Module TensorProduct
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {E F : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
  {p : ℕ} [Fact p.Prime] {l : Ultrafilter ℕ}

theorem Approaches.map {x : ℕ → E} {z : ℂ_[p] ⊗[ℚ] E}
    (h : Approaches l x z) (f : E →ₗ[ℚ] F) :
    Approaches l (fun n => f (x n)) (f.baseChange ℂ_[p] z) := by
  intro g
  have he : extendLinear p g (f.baseChange ℂ_[p] z) = extendLinear p (g.comp f) z := by
    clear h
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [extendLinear,LinearMap.baseChange_tmul,Module.Dual.baseChange_apply_tmul,
        LinearMap.comp_apply]
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  rw [he]
  exact h (g.comp f)

theorem vector_limit [FiniteDimensional ℚ E] (p : ℕ) [Fact p.Prime]
    (l : Ultrafilter ℕ) (x : ℕ → E) (hx : ∀ n, x n ≠ 0) :
    ∃ (t : ℕ → ℚ) (b : ℂ_[p] ⊗[ℚ] E), (∀ n, t n ≠ 0) ∧ b ≠ 0 ∧
      Approaches l (fun n => t n • x n) b := by
  let v := Module.finBasis ℚ E
  let a (n : ℕ) i := v.repr (x n) i
  have ha (n) : a n ≠ 0 := by
    intro he
    apply hx n
    rw [← v.sum_repr (x n)]
    change (∑ i, a n i • v i) = 0
    simp [he]
  obtain ⟨t,b,ht,hb,h⟩ := projective_limit_cp p l a ha
  let u := ∑ i, b i • ((1 : ℂ_[p]) ⊗ₜ[ℚ] v i)
  have hu : u ≠ 0 := by
    intro hz
    apply hb
    apply funext
    have he : (∑ i, b i • (v.baseChange ℂ_[p]) i) = 0 := by
      simpa only [Basis.baseChange_apply] using hz
    exact Fintype.linearIndependent_iff.mp (v.baseChange ℂ_[p]).linearIndependent b he
  refine ⟨t,u,ht,hu,?_⟩
  have he (n : ℕ) : (∑ i, (t n * a n i) • v i) = t n • x n := by
    simp only [mul_smul,← Finset.smul_sum,a,v.sum_repr]
  simpa only [he] using (approaches_sum (a := fun n i => t n * a n i) v h)

end CuspMove

end
end MoveVector

section MoveContinuity

/-!
Weak rational-coordinate convergence on scalar extensions. Multiplication
is continuous when one factor lies in a fixed finite-dimensional space.
-/

open Filter Module TensorProduct
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {E : Type} [AddCommGroup E] [Module ℚ E] {p : ℕ} [Fact p.Prime]
    {l : Ultrafilter ℕ} {x y : ℕ → E} {u v : ℂ_[p] ⊗[ℚ] E}

theorem dual_coord {ι : Type*} (b : Basis ι ℚ E) (z : ℂ_[p] ⊗[ℚ] E) (i : ι) :
    extendLinear p (b.coord i) z = (b.baseChange ℂ_[p]).repr z i := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [extendLinear,Module.Dual.baseChange_apply_tmul,Basis.baseChange_repr_tmul];rfl
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]

theorem Approaches.unique (hx : Approaches l x u) (hy : Approaches l x v) : u = v := by
  let b := Module.Free.chooseBasis ℚ E
  apply (b.baseChange ℂ_[p]).repr.injective
  ext i
  rw [←dual_coord,←dual_coord]
  exact tendsto_nhds_unique (hx _) (hy _)

theorem Approaches.sum {ι : Type*} [Fintype ι] {x : ι → ℕ → E}
    {u : ι → ℂ_[p] ⊗[ℚ] E} (h : ∀ i, Approaches l (x i) (u i)) :
    Approaches l (fun n => ∑ i, x i n) (∑ i, u i) := by
  intro g
  simp only [map_sum,Rat.cast_sum]
  exact tendsto_finsetSum _ fun i _ => h i g

theorem Approaches.smul {t : ℕ → ℚ} {b : ℂ_[p]} (hx : Approaches l x u)
    (ht : Tendsto (fun n => (t n : ℂ_[p])) (l : Filter ℕ) (𝓝 b)) :
    Approaches l (fun n => t n • x n) (b • u) := by
  intro g
  simp only [map_smul,smul_eq_mul,Rat.cast_mul]
  exact ht.mul (hx g)

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem lmul_variable (a : A) (z : ℂ_[p] ⊗[ℚ] A) :
    (Algebra.lmul ℚ A a).baseChange ℂ_[p] z = ((1 : ℂ_[p]) ⊗ₜ[ℚ] a) * z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x => rw [LinearMap.baseChange_tmul,Algebra.TensorProduct.tmul_mul_tmul,one_mul];rfl
  | add x y hx hy => rw [map_add,hx,hy,mul_add]

theorem Approaches.mul [FiniteDimensional ℚ E] (f : E →ₗ[ℚ] A) (hx : Approaches l x u)
    {y : ℕ → A} {v : ℂ_[p] ⊗[ℚ] A} (hy : Approaches l y v) :
    Approaches l (fun n => f (x n) * y n) (f.baseChange ℂ_[p] u * v) := by
  let b := Module.finBasis ℚ E
  have h (i) : Approaches l (fun n => (b.repr (x n) i) • (f (b i) * y n))
      (((b.baseChange ℂ_[p]).repr u i) • (((1:ℂ_[p]) ⊗ₜ[ℚ] f (b i)) * v)) := by
    rw [← lmul_variable,←dual_coord]
    exact (hy.map (Algebra.lmul ℚ A (f (b i)))).smul (hx (b.coord i))
  have he (n) : (∑ i, (b.repr (x n) i) • (f (b i) * y n)) = f (x n) * y n := by
    simp only [← smul_mul_assoc,←Finset.sum_mul,←map_smul,←map_sum,b.sum_repr]
  have he' : (∑ i, ((b.baseChange ℂ_[p]).repr u i) •
      (((1:ℂ_[p]) ⊗ₜ[ℚ] f (b i)) * v)) = f.baseChange ℂ_[p] u * v := by
    conv_rhs => rw [←(b.baseChange ℂ_[p]).sum_repr u]
    simp only [map_sum,map_smul,Basis.baseChange_apply,LinearMap.baseChange_tmul,
      Finset.sum_mul,smul_mul_assoc]
  simpa only [he,he'] using Approaches.sum h

end CuspMove

end
end MoveContinuity

section MoveQuotient

/-!
Specializing a bounded-degree divisibility relation. Projectivizing the
pair (1,w) handles the possibility of an unbounded quotient. A nonzero
limit for the divisor rules out a point at infinity.
-/

open Module Filter TensorProduct
open scoped Topology TensorProduct Classical
noncomputable section
namespace CuspMove

variable {p : ℕ} [Fact p.Prime] {E F : Type} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] {l : Ultrafilter ℕ}

theorem prod_joint {z : ℂ_[p] ⊗[ℚ] (ℚ × E)}
    (h₁ : extendLinear p (LinearMap.fst ℚ ℚ E) z = 0)
    (h₂ : (LinearMap.snd ℚ ℚ E).baseChange ℂ_[p] z = 0) : z = 0 := by
  let t := (LinearMap.inr ℚ ℚ E).baseChange ℂ_[p]
  have he : z = extendLinear p (LinearMap.fst ℚ ℚ E) z ⊗ₜ[ℚ] ((1:ℚ),(0:E)) +
      t ((LinearMap.snd ℚ ℚ E).baseChange ℂ_[p] z) := by
    clear h₁ h₂
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      rw [extendLinear,Module.Dual.baseChange_apply_tmul,LinearMap.baseChange_tmul,
        TensorProduct.smul_tmul]
      change _ = _ + (LinearMap.inr ℚ ℚ E).baseChange ℂ_[p] _
      rw [LinearMap.baseChange_tmul,←TensorProduct.tmul_add]
      simp
    | add x y hx hy =>
      rw [map_add,map_add,map_add,TensorProduct.add_tmul,add_add_add_comm]
      exact congrArg₂ (· + ·) hx hy
  simpa only [h₁,h₂,TensorProduct.zero_tmul,map_zero,zero_add] using he

theorem limit_with_scale [FiniteDimensional ℚ E] (p : ℕ) [Fact p.Prime]
    (l : Ultrafilter ℕ) (w : ℕ → E) :
    ∃ (s : ℕ → ℚ) (a : ℂ_[p]) (z : ℂ_[p] ⊗[ℚ] E),
      Tendsto (fun n => (s n : ℂ_[p])) (l : Filter ℕ) (𝓝 a) ∧
      Approaches l (fun n => s n • w n) z ∧ (a = 0 → z ≠ 0) := by
  obtain ⟨s,b,_,hb,ht⟩ := vector_limit p l (fun n => ((1:ℚ),w n)) (fun _ => by simp)
  refine ⟨s,extendLinear p (LinearMap.fst ℚ ℚ E) b,
    (LinearMap.snd ℚ ℚ E).baseChange ℂ_[p] b,?_,?_,fun ha hz => hb (prod_joint ha hz)⟩
  · simpa only [map_smul,LinearMap.fst_apply,smul_eq_mul,mul_one] using
      ht (LinearMap.fst ℚ ℚ E)
  · simpa only [map_smul,LinearMap.snd_apply] using ht.map (LinearMap.snd ℚ ℚ E)

variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem limit_divisible [IsDomain (ℂ_[p] ⊗[ℚ] A)] [FiniteDimensional ℚ E]
    [FiniteDimensional ℚ F] (f : F →ₗ[ℚ] A) (e : E →ₗ[ℚ] A)
    (hi : Function.Injective (e.baseChange ℂ_[p]))
    {x : ℕ → F} {u : ℂ_[p] ⊗[ℚ] F} {y : ℕ → A} {v : ℂ_[p] ⊗[ℚ] A}
    (hx : Approaches l x u) (hy : Approaches l y v) (hu : f.baseChange ℂ_[p] u ≠ 0)
    (h : ∀ i, ∃ w, y i = f (x i) * e w) :
    ∃ z, v = f.baseChange ℂ_[p] u * e.baseChange ℂ_[p] z := by
  choose w hw using h
  obtain ⟨s,a,z,ha,hz,hne⟩ := limit_with_scale p l w
  have H := hx.mul f (hz.map e)
  have h' : Approaches l (fun n => s n • y n) (f.baseChange ℂ_[p] u * e.baseChange ℂ_[p] z) := by
    simp only [hw,mul_smul_comm,map_smul] at H ⊢
    exact H
  have he := (hy.smul ha).unique h'
  have ha' : a ≠ 0 := by
    intro h₀
    rw [h₀,zero_smul] at he
    exact mul_ne_zero hu ((map_ne_zero_iff _ hi).mpr (hne h₀)) he.symm
  refine ⟨a⁻¹ • z,?_⟩
  rw [map_smul,mul_smul_comm,←he,inv_smul_smul₀ ha']

end CuspMove

end
end MoveQuotient

section MoveColength

/-!
The colength of a principal ideal is the degree of its generator.
For sections with prescribed zeros, count both the affine colength
and missing leading coefficients at infinity.
-/

open Module
noncomputable section
namespace CuspMove.Filtration

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {c : ℕ}
    (D : Filtration k A c)

theorem projected_bound {I : Ideal A} {U : Submodule k A} {n : ℕ}
    (hU : U ≤ D.V n) (hi : ∀ u ∈ U, u ∈ I) (hs : Function.Surjective (D.projection I n)) :
    finrank k (A ⧸ I) + finrank k U ≤ finrank k (D.V n) := by
  haveI := D.finite n
  have hk : U ≤ ((LinearMap.ker (D.projection I n)).map (D.V n).subtype) := by
    intro u hu
    exact ⟨⟨u,hU hu⟩,Ideal.Quotient.eq_zero_iff_mem.mpr (hi _ hu),rfl⟩
  have h := (Submodule.finrank_mono hk).trans (Submodule.finrank_map_le _ _)
  have he := (D.projection I n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  omega

theorem principal_lower {x : A} (hx : x ≠ 0) :
    D.d x ≤ finrank k (A ⧸ Ideal.span {x}) := by
  let I : Ideal A := Ideal.span {x}
  let n := c + D.d x
  haveI := D.finite n
  haveI := D.finite c
  let f := D.projection I n
  have hs : Function.Surjective f :=
    D.projection_surj (Ideal.mem_span_singleton_self x) hx le_rfl
  have hker : (LinearMap.ker f).map (D.V n).subtype ≤ (D.V c).map (Algebra.lmul k A x) := by
    rintro _ ⟨y,hy,rfl⟩
    have hi : (y : A) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hy)
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hi
    refine ⟨z,?_,hz.symm⟩
    by_cases hz₀ : z = 0
    · rw [hz₀];exact (D.V c).zero_mem
    have hle : D.d (y : A) ≤ c + D.d x := D.mem.mp y.property
    rw [hz,D.mult hx hz₀] at hle
    exact D.mem.mpr (by omega)
  have hk := (Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _)
  rw [←(Submodule.equivMapOfInjective _ (D.V n).subtype_injective _).finrank_eq] at hk
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at he
  have hg := D.grow (m := c) (n := n) le_rfl (by unfold n;omega)
  change D.d x ≤ finrank k (A ⧸ I)
  omega

/-- The parameter m is the fixed level 4c. A codimension-c subspace
contains a nonzero element at level 2c and has pole at least 3c. -/
theorem inner_nonzero {U : Submodule k A} (hu : U ≤ D.V (4*c))
    (h : finrank k (D.V (4*c)) ≤ finrank k U + c) :
    ∃ u ∈ U, u ≠ 0 ∧ D.d u ≤ 2*c := by
  haveI := D.finite (4*c)
  haveI := D.finite (2*c)
  haveI := Submodule.finiteDimensional_of_le hu
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (D.V (2*c))
  have hb := Submodule.finrank_mono (sup_le hu (D.mono (show 2*c ≤ 4*c by omega)))
  have hg := D.grow (m := c) (n := 2*c) le_rfl (by omega)
  have hp := D.positive
  have hn : U ⊓ D.V (2*c) ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at he
    omega
  obtain ⟨x,hx,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨x,hx.1,h₀,D.mem.mp hx.2⟩

theorem colength_bound {U : Submodule k A} (hu : U ≤ D.V (4*c))
    (h : finrank k (D.V (4*c)) ≤ finrank k U + c)
    {m : ℕ} (hm : m ≤ 4*c) (hU : U ≤ D.V m) :
    finrank k (A ⧸ Ideal.span (U : Set A)) + 4*c ≤ c + m := by
  haveI := D.finite m
  haveI := D.finite (4*c)
  have h₃ : 3*c ≤ m := by
    by_contra! hlt
    have hstrict : c ≤ m := by
      by_contra! hm'
      haveI := D.finite c
      have hm₁ := Submodule.finrank_mono (hU.trans (D.mono hm'.le))
      have hg := D.grow (m := c) (n := 4*c) le_rfl (by omega)
      omega
    have hg := D.grow hstrict hm
    have hdim := Submodule.finrank_mono hU
    omega
  obtain ⟨u,hu',h₀,hd⟩ := D.inner_nonzero hu h
  have hmem (v : A) (hv : v ∈ U) : v ∈ Ideal.span (U : Set A) := Ideal.subset_span hv
  have he := D.projected_bound hU hmem (D.projection_surj (hmem u hu') h₀ (by omega))
  have hg := D.grow (m := m) (n := 4*c) (by omega) hm
  omega

end CuspMove.Filtration

end
end MoveColength

section MoveProduct

/-! No loss of imposed zeros in a limiting pair of spaces of sections. -/

open Module
open scoped Pointwise
noncomputable section
namespace CuspMove.Filtration

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {c : ℕ}
    (D : Filtration k A c)

theorem highest {U : Submodule k A} {n : ℕ} (hU : U ≤ D.V n)
    (hu : ∃ u ∈ U, u ≠ 0) :
    ∃ u ∈ U, u ≠ 0 ∧ U ≤ D.V (D.d u) := by
  classical
  have h : ∃ n, U ≤ D.V n := ⟨n,hU⟩
  let m := Nat.find h
  have hm : U ≤ D.V m := Nat.find_spec h
  by_cases hm₀ : m = 0
  · obtain ⟨u,hu,h₀⟩ := hu
    exact ⟨u,hu,h₀,hm.trans (D.mono (by omega))⟩
  have hn : ¬ U ≤ D.V (m-1) := Nat.find_min h (show m-1 < m by omega)
  obtain ⟨u,hx,hx'⟩ := IsConcreteLE.not_le_iff_exists.mp hn
  have he : m ≤ D.d u := by
    have : ¬ D.d u ≤ m-1 := mt D.mem.mpr hx'
    omega
  exact ⟨u,hx,fun e => hx' (e.symm ▸ (D.V (m-1)).zero_mem),hm.trans (D.mono he)⟩

variable [IsDedekindDomain A]

theorem product_exact {U V : Submodule k A} {h : A}
    (hU : U ≤ D.V (4*c)) (hV : V ≤ D.V (4*c))
    (h₁ : finrank k (D.V (4*c)) ≤ finrank k U + c)
    (h₂ : finrank k (D.V (4*c)) ≤ finrank k V + c)
    (h₀ : h ≠ 0) (prod : ∀ u ∈ U, ∀ v ∈ V, ∃ w ∈ D.V (6*c), u*v = h*w) :
    h ∈ Ideal.span (U : Set A) * Ideal.span (V : Set A) ∧
    ∃ u ∈ U, ∃ v ∈ V, u ≠ 0 ∧ v ≠ 0 ∧ D.d u + D.d v = D.d h + 6*c := by
  obtain ⟨x,hx,hx₀,_⟩ := D.inner_nonzero hU h₁
  obtain ⟨y,hy,hy₀,_⟩ := D.inner_nonzero hV h₂
  obtain ⟨u,hu,hu₀,hum⟩ := D.highest hU ⟨x,hx,hx₀⟩
  obtain ⟨v,hv,hv₀,hvm⟩ := D.highest hV ⟨y,hy,hy₀⟩
  obtain ⟨w,hw,he⟩ := prod u hu v hv
  have hw₀ : w ≠ 0 := fun e => (mul_ne_zero hu₀ hv₀) (he.trans (by rw [e,mul_zero]))
  have hdeg := congrArg D.d he
  rw [D.mult hu₀ hv₀,D.mult h₀ hw₀] at hdeg
  have hdeg' := D.mem.mp hw
  let I := Ideal.span (U : Set A)
  let J := Ideal.span (V : Set A)
  let H : Ideal A := Ideal.span {h}
  have hI : I ≠ ⊥ := fun e => hu₀ (show u ∈ (⊥ : Ideal A) from
    e ▸ (show u ∈ I from Ideal.subset_span hu))
  have hJ : J ≠ ⊥ := fun e => hv₀ (show v ∈ (⊥ : Ideal A) from
    e ▸ (show v ∈ J from Ideal.subset_span hv))
  have hH : H ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp h₀
  have hP : I*J ≠ ⊥ := mul_ne_zero hI hJ
  haveI := D.finite_quotient I hI
  haveI := D.finite_quotient J hJ
  haveI := D.finite_quotient H hH
  haveI := D.finite_quotient (I*J) hP
  have hin : I*J ≤ H := by
    unfold I J
    rw [Ideal.span_mul_span,Ideal.span_le]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨z,_,hz⟩ := prod a ha b hb
    exact Ideal.mem_span_singleton.mpr ⟨z,hz⟩
  have hli : finrank k (A ⧸ I) + 4*c ≤ c + D.d u :=
    D.colength_bound hU h₁ (D.mem.mp (hU hu)) hum
  have hlj : finrank k (A ⧸ J) + 4*c ≤ c + D.d v :=
    D.colength_bound hV h₂ (D.mem.mp (hV hv)) hvm
  have htop : D.d h ≤ finrank k (A ⧸ H) := D.principal_lower h₀
  have hle := colength_mono k hin
  have hmul := colength_mul_le k I J hP
  have heq := eq_of_colength k hin (by omega)
  exact ⟨heq.symm ▸ (show h ∈ H from Ideal.mem_span_singleton_self _),
    u,hu,v,hv,hu₀,hv₀,by omega⟩

end CuspMove.Filtration

end
end MoveProduct

section MoveSpecialize

/-! Specializing sections and their products in fixed degrees 2c, 4c and 6c. -/

open Module TensorProduct
open scoped TensorProduct Classical
noncomputable section
namespace CuspMove

variable {A : Type} [CommRing A] [Algebra ℚ A] {p c : ℕ} [Fact p.Prime]

theorem sub_inj (U : Submodule ℚ A) :
    Function.Injective (U.subtype.baseChange ℂ_[p]) :=
  fun _ _ h => Submodule.toBaseChange_injective ℂ_[p] U (Subtype.ext h)

def specialize (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ)
    {U : Submodule ℚ A} (P : ℕ → Submodule ℚ U) :
    Submodule ℂ_[p] (ℂ_[p] ⊗[ℚ] A) :=
  (limitSubspace p l P).map (U.subtype.baseChange ℂ_[p])

theorem specialize_le (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ)
    {U : Submodule ℚ A} (P : ℕ → Submodule ℚ U) :
    specialize p l P ≤ U.baseChange ℂ_[p] :=
  fun _ ⟨x,_,h⟩ => ⟨x,h⟩

theorem specialize_rank (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ)
    {U : Submodule ℚ A} [FiniteDimensional ℚ U] (P : ℕ → Submodule ℚ U) (c : ℕ)
    (hc : ∀ n, finrank ℚ U ≤ finrank ℚ (P n) + c) :
    finrank ℂ_[p] (U.baseChange ℂ_[p]) ≤ finrank ℂ_[p] (specialize p l P) + c := by
  unfold specialize
  rw [←(Submodule.toBaseChange.toLinearEquiv ℂ_[p] U).finrank_eq,
    ←(Submodule.equivMapOfInjective _ (sub_inj U) _).finrank_eq]
  exact limit_rank p l P c hc

theorem specialize_product [IsDomain (ℂ_[p] ⊗[ℚ] A)] (l : Ultrafilter ℕ)
    {H U V : Submodule ℚ A} [FiniteDimensional ℚ H] [FiniteDimensional ℚ U]
    [FiniteDimensional ℚ V] (P Q : ℕ → Submodule ℚ U)
    {h : ℕ → H} {b : ℂ_[p] ⊗[ℚ] H} (hb : b ≠ 0) (ha : Approaches l h b)
    (hm : ∀ n, ∀ x ∈ P n, ∀ y ∈ Q n, ∃ z : V, (x:A)*(y:A) = (h n:A)*(z:A)) :
    ∀ x ∈ specialize p l P, ∀ y ∈ specialize p l Q, ∃ z ∈ V.baseChange ℂ_[p],
      x*y = H.subtype.baseChange ℂ_[p] b * z := by
  let g := H.subtype.baseChange ℂ_[p] b
  let N := (V.baseChange ℂ_[p]).map (Algebra.lmul ℂ_[p] _ g)
  have hgen {x y : ℂ_[p] ⊗[ℚ] U}
      {s t : ℕ → U} (hs : ∀ n, s n ∈ P n) (hx : Approaches l s x)
      (ht : ∀ n, t n ∈ Q n) (hy : Approaches l t y) :
      U.subtype.baseChange ℂ_[p] x * U.subtype.baseChange ℂ_[p] y ∈ N := by
    have hxy := hx.mul U.subtype (hy.map U.subtype)
    obtain ⟨z,hz⟩ := limit_divisible H.subtype V.subtype (sub_inj V) ha hxy
      ((map_ne_zero_iff _ (sub_inj H)).mpr hb) (fun n => hm n (s n) (hs n) (t n) (ht n))
    exact ⟨_,⟨z,rfl⟩,hz.symm⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  suffices hm' : U.subtype.baseChange ℂ_[p] x * U.subtype.baseChange ℂ_[p] y ∈ N by
    obtain ⟨z,hz,he⟩ := hm'
    exact ⟨z,hz,he.symm⟩
  unfold limitSubspace at hx hy
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,add_mul];exact N.add_mem ha hb
  | smul c a _ ha => rw [map_smul,smul_mul_assoc];exact N.smul_mem c ha
  | mem x hx =>
    obtain ⟨s,hs,hxs⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [map_add,mul_add];exact N.add_mem ha hb
    | smul c a _ ha => rw [map_smul,mul_smul_comm];exact N.smul_mem c ha
    | mem y hy =>
      obtain ⟨t,ht,hyt⟩ := hy
      exact hgen hs hxs ht hyt

end CuspMove

end
end MoveSpecialize

section MoveAssembly

/-!
Passage from a moving rational pair to its two limiting spaces over Cp.
All the products are in a single fixed filtration degree.
-/

open Module TensorProduct
open scoped TensorProduct Classical
noncomputable section
namespace CuspMove.Chart

variable {A : Type} [CommRing A] [Algebra ℚ A] {c : ℕ} (C : Chart A c)
  [IsDedekindDomain A] [Algebra.FiniteType ℚ A]

theorem exact_limit (p : ℕ) [Fact p.Prime] (l : Ultrafilter ℕ)
    (P Q : ℕ → Submodule ℚ (C.U (4*c)))
    (hP : ∀ n, finrank ℚ (C.U (4*c)) ≤ finrank ℚ (P n) + c)
    (hQ : ∀ n, finrank ℚ (C.U (4*c)) ≤ finrank ℚ (Q n) + c)
    (h : ℕ → C.U (2*c)) (hh : ∀ n, h n ≠ 0)
    (hpq : ∀ n, ∀ x ∈ P n, ∀ y ∈ Q n,
      ∃ z : C.U (6*c), (x:A)*(y:A) = (h n:A)*(z:A)) :
    ∃ (a : ℕ → A) (b : ℂ_[p] ⊗[ℚ] A), b ≠ 0 ∧ Approaches l a b ∧
      b ∈ Ideal.span (specialize p l P : Set (ℂ_[p] ⊗[ℚ] A)) *
        Ideal.span (specialize p l Q : Set (ℂ_[p] ⊗[ℚ] A)) ∧
      ∃ u ∈ specialize p l P, ∃ v ∈ specialize p l Q,
        u ≠ 0 ∧ v ≠ 0 ∧ C.degree u + C.degree v = C.degree b + 6*c := by
  haveI := C.finite (2*c)
  haveI := C.finite (4*c)
  haveI := C.finite (6*c)
  haveI := C.dedekind ℂ_[p]
  obtain ⟨t,z,ht,hz,ha⟩ := vector_limit p l h hh
  let f := (C.U (2*c)).subtype
  have h₀ := (map_ne_zero_iff _ (sub_inj (p := p) (C.U (2*c)))).mpr hz
  have hm := specialize_product (V := C.U (6*c)) l P Q hz ha (by
    intro n x hx y hy
    obtain ⟨w,hw⟩ := hpq n x hx y hy
    refine ⟨(t n)⁻¹ • w,?_⟩
    simp only [Submodule.coe_smul_of_tower,smul_mul_assoc,mul_smul_comm,
      inv_smul_smul₀ (ht n),smul_inv_smul₀ (ht n),hw])
  exact ⟨_,_,h₀,ha.map f,(C.filtration ℂ_[p]).product_exact
    (specialize_le p l P) (specialize_le p l Q)
    (specialize_rank p l P c hP) (specialize_rank p l Q c hQ) h₀ hm⟩

end CuspMove.Chart

end
end MoveAssembly
