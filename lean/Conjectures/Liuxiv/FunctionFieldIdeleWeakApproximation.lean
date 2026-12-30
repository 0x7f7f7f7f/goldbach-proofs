import Conjectures.Liuxiv.FunctionFieldWeakApproximation
import Conjectures.Liuxiv.FunctionFieldIdeleDivisor

/-!
# Weak approximation and the vanishing of idele characters

Jihao Liu, liuxiv:2612.0205v2, Proposition 3.3, Step 5, p. 26.
For the multiplicative group we use triviality on the whole local
multiplicative group off a finite set. Triviality on local integral
units alone only gives an unramified character.
-/

noncomputable section
namespace Liuxiv.FunctionFieldIdeleWeakApproximation

open FunctionFieldIdeleTopology FunctionFieldWeakApproximation
open scoped Classical

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (v : GlobalFunctionFieldPlace k F) (S : Finset (GlobalFunctionFieldPlace k F))
variable (a : (FunctionFieldAdeleRing k F)ˣ)

/-- Inclusion of one local multiplicative group. -/
def single : v.localFieldˣ →* (FunctionFieldAdeleRing k F)ˣ :=
  (ideleGroupEquiv k F).symm.toMonoidHom.comp (RestrictedProduct.mulSingleMonoidHom localUnits v)

def factor : (FunctionFieldAdeleRing k F)ˣ →* v.localFieldˣ :=
  (RestrictedProduct.evalMonoidHom (B := localUnits)
    (fun w : GlobalFunctionFieldPlace k F => w.localFieldˣ) v).comp (ideleGroupEquiv k F).toMonoidHom

theorem factor_apply : factor v a = ideleGroupEquiv k F a v := rfl

theorem factor_single (u : v.localFieldˣ) : factor v (single v u) = u := by
  rw [factor_apply, single, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  exact RestrictedProduct.mulSingle_eq_same localUnits v u

theorem factor_ne {w : GlobalFunctionFieldPlace k F} (hne : w ≠ v) (u : v.localFieldˣ) :
    factor w (single v u) = 1 := by
  rw [factor_apply, single, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  exact RestrictedProduct.mulSingle_eq_of_ne localUnits u hne

theorem single_injective : Function.Injective (single v) :=
  Function.LeftInverse.injective (factor_single v)

def truncate : (FunctionFieldAdeleRing k F)ˣ :=
  ∏ w ∈ S, single w (factor w a)

theorem factor_truncate_mem (hv : v ∈ S) : factor v (truncate S a) = factor v a := by
  rw [truncate, map_prod, Finset.prod_eq_single_of_mem v hv]
  · exact factor_single v _
  · intro w _ hw
    exact factor_ne w hw.symm _

theorem factor_truncate_notMem (hv : v ∉ S) : factor v (truncate S a) = 1 := by
  rw [truncate, map_prod]
  exact Finset.prod_eq_one fun w hw => factor_ne w (w := v) (fun he => hv (he.symm ▸ hw)) _

theorem block_truncate : block S (truncate S a) = block S a :=
  funext fun w => factor_truncate_mem w.val S a w.property

theorem tail_remainder (T : Finset (GlobalFunctionFieldPlace k F)) (hst : S ⊆ T)
    (ht : ∀ w, w ∉ T → factor w a ∈ localUnits w) :
    a / truncate T a ∈ level S ⊥ := by
  rw [mem_level]
  constructor
  · change block S (a / truncate T a) = 1
    rw [map_div, div_eq_one]
    exact funext fun i => (factor_truncate_mem i.val T a (hst i.property)).symm
  · intro w hw
    rw [← factor_apply, map_div]
    by_cases hi : w ∈ T
    · rw [factor_truncate_mem w T a hi, div_eq_mul_inv, mul_inv_cancel]
      exact (localUnits w).one_mem
    · rw [factor_truncate_notMem w T a hi, div_one]
      exact ht w hi

variable (L : Subgroup (FunctionFieldAdeleRing k F)ˣ)
variable (ho : IsOpen (L : Set (FunctionFieldAdeleRing k F)ˣ))

include ho in
theorem finite_reduction :
    ∃ T : Finset (GlobalFunctionFieldPlace k F), a / truncate T a ∈ L := by
  obtain ⟨U, hu⟩ := exists_tail_in_open L ho
  obtain ⟨B, hb⟩ := compact_uniform_tail {a} isCompact_singleton
  refine ⟨U ∪ B, hu (tail_remainder U a _ Finset.subset_union_left ?_)⟩
  exact fun w hw => hb a (Set.mem_singleton _) w (fun hm => hw (Finset.mem_union_right _ hm))

theorem truncate_mem (hl : ∀ v, single v (factor v a) ∈ L) :
    truncate S a ∈ L :=
  L.prod_mem fun v _ => hl v

include ho in
theorem mem_of_singles (hl : ∀ v, single v (factor v a) ∈ L) : a ∈ L := by
  obtain ⟨T, ht⟩ := finite_reduction a L ho
  simpa only [div_mul_cancel] using L.mul_mem ht (truncate_mem T a L hl)

include ho in
theorem block_ker_le (hs : ∀ v ∉ S, ∀ u, single v u ∈ L) : (block S).ker ≤ L := by
  intro x hx
  apply mem_of_singles x L ho
  intro w
  by_cases hw : w ∈ S
  · have he : factor w x = 1 := congrFun (MonoidHom.mem_ker.mp hx) ⟨w, hw⟩
    rw [he, map_one]
    exact L.one_mem
  · exact hs w hw _

include ho in
theorem open_eq_top_of_dense
    (hs : ∀ v ∉ S, ∀ u, single v u ∈ L)
    (hd : Dense (block S '' (L : Set (FunctionFieldAdeleRing k F)ˣ))) : L = ⊤ := by
  apply top_unique
  intro x _
  have hclosed := (L.map (block S)).isClosed_of_isOpen (block_isOpenMap S _ ho)
  have hx : block S x ∈ L.map (block S) := closure_minimal (Set.Subset.refl _) hclosed (hd (block S x))
  obtain ⟨y, hy, he⟩ := hx
  have hxy : x / y ∈ (block S).ker := by
    rw [MonoidHom.mem_ker, map_div, he, div_eq_one]
  simpa only [div_mul_cancel] using L.mul_mem (block_ker_le S L ho hs hxy) hy

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

theorem block_diagonal (x : Fˣ) :
    block S (diagonalUnitsEmbedding h x) =
      diagonalUnits (fun v : S => v.val) x := rfl

theorem dense_block :
    DenseRange ((block S).comp (diagonalUnitsEmbedding h)) :=
  dense_diagonalUnits (fun v : S => v.val) h Subtype.val_injective

include ho in
theorem open_eq_top
    (hs : ∀ v ∉ S, ∀ u, single v u ∈ L)
    (hd : ∀ u : Fˣ, diagonalUnitsEmbedding h u ∈ L) : L = ⊤ := by
  apply open_eq_top_of_dense S L ho hs
  apply (dense_block S h).mono
  rintro _ ⟨x, rfl⟩
  exact ⟨_, hd x, rfl⟩

variable {C : Type*} [Group C] (χ : (FunctionFieldAdeleRing k F)ˣ →* C)
variable (hc : IsOpen (χ.ker : Set (FunctionFieldAdeleRing k F)ˣ))

include hc in
theorem trivial_off_finset
    (hs : ∀ v ∉ S, ∀ u, χ (single v u) = 1)
    (hd : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1) : χ = 1 := by
  have ht := open_eq_top S χ.ker hc h hs hd
  apply MonoidHom.ext
  intro x
  exact MonoidHom.mem_ker.mp (show x ∈ χ.ker by rw [ht]; exact Subgroup.mem_top x)

include hc in
theorem trivial_of_cofinite
    (hs : ∀ᶠ v in Filter.cofinite, ∀ u, χ (single v u) = 1)
    (hd : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1) : χ = 1 := by
  let T := (Filter.eventually_cofinite.mp hs).toFinset
  refine trivial_off_finset T h χ hc ?_ hd
  intro w hw
  by_contra hn
  apply hw
  unfold T
  rw [Set.Finite.mem_toFinset]
  exact hn

open FunctionFieldIdeleDivisor

theorem unit_times_power (z : v.localFieldˣ) :
    ∃ u ∈ localUnits v, z = u * uniformizerAt h v ^ ordAt h v z := by
  let n := ordAt h v z
  let π := uniformizerAt h v
  refine ⟨z * π ^ (-n), ?_, ?_⟩
  · rw [← ordAt_eq_zero_iff h, ordAt_mul, ordAt_zpow]
    rw [show ordAt h v π = 1 from ordAt_uniformizerAt h v, mul_one, ← sub_eq_add_neg]
    exact sub_self _
  · change z = z * π ^ (-n) * π ^ n
    rw [zpow_neg, mul_assoc, inv_mul_cancel, mul_one]

theorem local_trivial_iff :
    (∀ u, χ (single v u) = 1) ↔
      (∀ u ∈ localUnits v, χ (single v u) = 1) ∧ χ (single v (uniformizerAt h v)) = 1 := by
  refine ⟨fun he => ⟨fun u _ => he u, he _⟩, ?_⟩
  rintro ⟨hu, hp⟩ z
  obtain ⟨u, hm, he⟩ := unit_times_power v h z
  calc
    χ (single v z) = χ (single v (u * uniformizerAt h v ^ ordAt h v z)) :=
      congrArg (fun r => χ (single v r)) he
    _ = 1 := by rw [map_mul, map_mul, map_zpow, map_zpow, hu u hm, hp, one_zpow, one_mul]

include hc in
theorem trivial_of_uniformizers
    (hu : ∀ v ∉ S, ∀ u ∈ localUnits v, χ (single v u) = 1)
    (hp : ∀ v ∉ S, χ (single v (uniformizerAt h v)) = 1)
    (hd : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1) : χ = 1 :=
  trivial_off_finset S h χ hc (fun v hv => (local_trivial_iff v h χ).mpr
    ⟨hu v hv, hp v hv⟩) hd

include hc in
theorem eq_of_local_eq (ψ : (FunctionFieldAdeleRing k F)ˣ →* C)
    (hψ : IsOpen (ψ.ker : Set (FunctionFieldAdeleRing k F)ˣ))
    (hs : ∀ v ∉ S, ∀ u, χ (single v u) = ψ (single v u))
    (hd : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = ψ (diagonalUnitsEmbedding h x)) :
    χ = ψ := by
  have hl : χ.ker ⊓ ψ.ker ≤ χ.eqLocus ψ := by
    intro x hx
    exact (MonoidHom.mem_ker.mp hx.1).trans (MonoidHom.mem_ker.mp hx.2).symm
  have ht := open_eq_top S (χ.eqLocus ψ) (Subgroup.isOpen_mono hl (hc.inter hψ)) h hs hd
  exact MonoidHom.ext fun x => show x ∈ χ.eqLocus ψ by rw [ht]; exact Subgroup.mem_top x

section Products

variable {ι : Type*} [Finite ι] [DecidableEq ι]
variable {κ K : ι → Type*} [∀ i, Field (κ i)] [∀ i, Field (K i)]
  [∀ i, Algebra (κ i) (K i)] [∀ i, Algebra (RatFunc (κ i)) (K i)]
  (g : ∀ i, IsGlobalFunctionField (κ i) (K i))
  (ξ : (∀ i, (FunctionFieldAdeleRing (κ i) (K i))ˣ) →* C)

omit [Finite ι] in
theorem product_diagonal_single (i : ι) (x : (K i)ˣ) :
    (fun j => diagonalUnitsEmbedding (g j) (Pi.mulSingle (M := fun t => (K t)ˣ) i x j)) =
      Pi.mulSingle (M := fun j => (FunctionFieldAdeleRing (κ j) (K j))ˣ) i
        (diagonalUnitsEmbedding (g i) x) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj, map_one]

/-- For an induced torus presented as a finite product of restrictions
of scalars, work factor by factor over the corresponding function fields. -/
theorem product_trivial
    (ho : IsOpen (ξ.ker : Set (∀ i, (FunctionFieldAdeleRing (κ i) (K i))ˣ)))
    (hl : ∀ i, ∀ᶠ w : GlobalFunctionFieldPlace (κ i) (K i) in Filter.cofinite,
      ∀ z, ξ (Pi.mulSingle i (single w z)) = 1)
    (hd : ∀ x : ∀ i, (K i)ˣ, ξ (fun i => diagonalUnitsEmbedding (g i) (x i)) = 1) :
    ξ = 1 := by
  apply MonoidHom.pi_ext
  intro i x
  let f := MonoidHom.mulSingle (fun j => (FunctionFieldAdeleRing (κ j) (K j))ˣ) i
  have hc : Continuous f := continuous_mulSingle
    (A := fun j => (FunctionFieldAdeleRing (κ j) (K j))ˣ) i
  have hm : ξ.comp f = 1 := by
    apply trivial_of_cofinite (g i) (ξ.comp f) (ho.preimage hc) (hl i)
    intro a
    have hp := hd (Pi.mulSingle i a)
    rw [product_diagonal_single] at hp
    exact hp
  exact DFunLike.congr_fun hm x

end Products

end Liuxiv.FunctionFieldIdeleWeakApproximation
end
