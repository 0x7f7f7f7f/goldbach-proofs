import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof12

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open MeasureTheory
open scoped Matrix.Norms.Elementwise
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}

theorem integral_strict [Measure.IsOpenPosMeasure μ] {g : Z → ℂ}
    (hc : Continuous g) (hi : Integrable g μ) (h : ∀ x, 0 < g x) (z : Z) :
    0 < ∫ x, g x ∂μ := by
  have hp (x : Z) : 0 < RCLike.re (g x) ∧ 0 = RCLike.im (g x) := Complex.pos_iff.mp (h x)
  apply Complex.pos_iff.mpr
  change 0 < RCLike.re (∫ x, g x ∂μ) ∧ 0 = RCLike.im (∫ x, g x ∂μ)
  rw [← integral_re hi,← integral_im hi]
  refine ⟨integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp hc) hi.re
    (fun x => (hp x).1.le) (x := z) (hp z).1.ne',?_⟩
  simp only [fun x => (hp x).2.symm,integral_zero]

def transposeReal : Square m →ₗ[ℝ] Square m where
  toFun x := xᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' := by intro c x; simp

def quadCL (x : Fin m → ℂ) : Square m →ₗ[ℂ] ℂ where
  toFun M := star x ⬝ᵥ (M *ᵥ x)
  map_add' := by intro a b;rw [Matrix.add_mulVec,dotProduct_add]
  map_smul' := by intro c a;rw [Matrix.smul_mulVec,dotProduct_smul];rfl

abbrev continuousENormOfGroup (E : Type) [NormedAddCommGroup E] :
    ContinuousENorm E := inferInstance
local instance matrixENorm (d : ℕ) : ContinuousENorm (Square d) :=
  continuousENormOfGroup (Square d)

theorem integral_pos_matrix [Measure.IsOpenPosMeasure μ] {g : Z → Square m}
    (hc : Continuous g) (hi : Integrable g μ) (h : ∀ x, (g x).PosDef) (z : Z) :
    (∫ x, g x ∂μ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · have e := (transposeReal (m := m)).toContinuousLinearMap.integral_comp_comm hi
    exact e.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => (h x).isHermitian))
  intro x hx
  let l := (quadCL x).toContinuousLinearMap
  change 0 < l (∫ y, g y ∂μ)
  refine lt_of_lt_of_eq ?_ (l.integral_comp_comm hi)
  exact integral_strict (l.continuous.comp hc) (l.integrable_comp hi)
    (fun y => (Matrix.posDef_iff_dotProduct_mulVec.mp (h y)).2 hx) z

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels 
open Matrix hiding mul_inv_rev
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open MeasureTheory
open scoped Matrix.Norms.Elementwise
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}
local instance (d : ℕ) : ContinuousENorm (Square d) := matrixENorm d

def congrCL (x : Square m) : Square m →ₗ[ℂ] Square m where
  toFun Y := xᴴ * Y * x
  map_add' := by intro a b;rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intro c a;rw [Matrix.mul_smul,Matrix.smul_mul];rfl

theorem gram_cont (L : Subgroup (GLPoints m ℂ)) :
    Continuous (fun x : L => ((x⁻¹).val.val)ᴴ * (1 : Square m) * (x⁻¹).val.val) := by
  have he : Continuous (fun x : L => (x⁻¹).val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)
  exact (he.matrix_conjTranspose.mul continuous_const).mul he

theorem invariant_gram (L : Subgroup (GLPoints m ℂ)) [CompactSpace L] :
    ∃ H : Square m, H.PosDef ∧ L ≤ isometries H := by
  let _ := borel L
  have : BorelSpace L := ⟨rfl⟩
  let μ := Measure.haar (G := L)
  let g (x : L) := ((x⁻¹).val.val)ᴴ * (1 : Square m) * ((x⁻¹).val.val)
  have hc : Continuous g := gram_cont L
  have hi : Integrable g μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (x : L) : (g x).PosDef :=
    Matrix.PosDef.conjTranspose_mul_mul_same Matrix.PosDef.one
      (Matrix.mulVec_injective_of_isUnit ((x⁻¹).val.isUnit))
  refine ⟨_,integral_pos_matrix hc hi hp 1,?_⟩
  intro a ha
  let b : L := ⟨a,ha⟩
  let l := (congrCL a.val).toContinuousLinearMap
  change l (∫ y, g y ∂μ) = _
  refine (l.integral_comp_comm hi).symm.trans ?_
  refine Eq.trans ?_ (integral_mul_left_eq_self g b⁻¹)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change b.val.valᴴ * g y * b.val.val = g (b⁻¹ * y)
  simp only [g,mul_inv_rev,inv_inv,Subgroup.coe_mul,Units.val_mul,Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

def Uniform (L : Subgroup (GLPoints m ℂ)) : Prop :=
  ∃ R : ℝ, ∀ g ∈ L, ∀ i j, ‖g.val i j‖ ≤ R

theorem bounded_gram (L : Subgroup (GLPoints m ℂ)) (h : Uniform L) :
    ∃ H : Square m, H.PosDef ∧ L ≤ isometries H := by
  obtain ⟨R,hR⟩ := h
  have := compact_bound L R hR
  obtain ⟨H,hp,hs⟩ := invariant_gram L.topologicalClosure
  exact ⟨H,hp,L.le_topologicalClosure.trans hs⟩

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)

theorem diag_word (z : ℂˣ) :
    (Integration.diagonal) z = Integration.upper z * lower (-((z⁻¹ : ℂˣ).val)) * Integration.upper z *
      (Integration.upper (-1) * lower 1 * Integration.upper (-1)) := by
  change Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero = _
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.diag2_coe,Integration.upper,lower,Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]

theorem axis_mem (i : ℤ) : (fun t : (SplitPoints 1 ℂ) => ((t 0)^i : ℂˣ).val) ∈ (modes ℂ 1) := by
  change _ ∈ weightSpan ℂ 1
  refine Submodule.subset_span ⟨fun _ => i,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem diagonal_reg (hp : polynomialRoots φ) :
    Regular (modes ℂ 1) (fun t : (SplitPoints 1 ℂ) => (φ ((Integration.diagonal) (t 0))).val) := by
  have hu : Regular (line ℂ) (fun z => (φ (Integration.upper z)).val) := hp.1
  have hl : Regular (line ℂ) (fun z => (φ (lower z)).val) := by
    have h := hp.2
    simp only [dagger_elementary] at h
    exact h
  have e : (fun t : (SplitPoints 1 ℂ) => (t 0 : ℂ)) ∈ (modes ℂ 1) := by simpa using axis_mem 1
  have f : (fun t : (SplitPoints 1 ℂ) => -((t 0)⁻¹ : ℂˣ).val) ∈ (modes ℂ 1) :=
    ((modes ℂ 1)).neg_mem (by simpa using axis_mem (-1))
  simp only [diag_word,map_mul,Units.val_mul]
  have a := substitute _ _ hu _ e
  have b := substitute _ _ hl _ f
  exact product _ (product _ (product _ a b) a) (constant _ _)

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)

theorem bar_regular {g : (SplitPoints 1 ℂ) → ℂ} (hg : g ∈ weightSpan ℂ 1) :
    (fun t => star (g (barT t))) ∈ weightSpan ℂ 1 := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  have e : (fun t => star (g (barT t))) =
      ∑ a ∈ c.support, star (c a) • ⇑(weightCharacter ℂ a) := by
    funext t
    rw [← hc]
    simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,weightCharacter,
      MonoidHom.coe_mk,OneHom.coe_mk,bar_weight,Units.coe_map,star_sum,star_mul']
    simp
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)

theorem dagger_diag (t : (SplitPoints 1 ℂ)) : dagger ((Integration.diagonal) (barT t 0)) = (Integration.diagonal) (t 0) := by
  apply Subtype.ext
  change (Matrix.SpecialLinearGroup.diag2 _ (barT t 0).ne_zero).valᴴ = (Matrix.SpecialLinearGroup.diag2 _ (t 0).ne_zero).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.diag2_coe,barT]

theorem rotated_adj (H : Square m) (s : RankOne) (hs : s ∈ compactRank)
    (h : φ s ∈ isometries H) : adjointAt φ H s := by
  unfold adjointAt
  rw [dagger_inv s (Matrix.mem_unitaryGroup_iff'.mpr hs),map_inv]
  have he : star (φ s).val * H * (φ s).val = H := h
  calc
    _ = (star (φ s).val * H * (φ s).val) * ((φ s)⁻¹).val := by rw [Matrix.mul_assoc _ (φ s).val,Units.mul_inv,Matrix.mul_one]
    _ = _ := by rw [he]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels 
open Matrix hiding zpow_neg
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)

theorem adj_diagonal (H : Square m) (hp : polynomialRoots φ)
    (h : φ ((Integration.diagonal) Reynolds.rotation) ∈ isometries H) (z : ℂˣ) :
    adjointAt φ H ((Integration.diagonal) z) := by
  have he := diagonal_reg φ hp
  have ha : Regular (modes ℂ 1) (fun t : (SplitPoints 1 ℂ) => (φ ((Integration.diagonal) (barT t 0))).valᴴ) :=
    fun i j => bar_regular (he j i)
  have eq (t : (SplitPoints 1 ℂ)) :
      (φ ((Integration.diagonal) (barT t 0))).valᴴ * H = H * (φ ((Integration.diagonal) (t 0))).val := by
    apply Matrix.ext
    intro i j
    have hm := ((modes ℂ 1)).sub_mem ((product _ ha (constant _ H)) i j)
      ((product _ (constant _ H) he) i j)
    have hz := lattice_dense Reynolds.rotation rotation_injective hm
    refine sub_eq_zero.mp (congrFun (hz ?_) t)
    intro s
    have ph : Phase (lattice Reynolds.rotation s) := fun a => rotation_weight a s
    have hd : adjointAt φ H ((Integration.diagonal) (barT (lattice Reynolds.rotation s) 0)) := by
      rw [bar_phase _ ph]
      change adjointAt φ H ((Integration.diagonal) ((Reynolds.rotation ^ (s.toAdd 0))⁻¹))
      rw [← zpow_neg]
      refine rotated_adj φ _ _ (diag_lattice _) ?_
      rw [map_zpow,map_zpow]
      exact (isometries H).zpow_mem h _
    unfold adjointAt at hd
    rw [dagger_diag] at hd
    exact sub_eq_zero.mpr (congrArg (fun M : Square m => M i j) hd)
  let t : (SplitPoints 1 ℂ) := fun _ => z
  have hb : barT (barT t) = t := by ext; simp [barT]
  have hd := eq (barT t)
  unfold adjointAt
  change (φ ((Integration.diagonal) (t 0))).valᴴ * H = H * (φ (dagger ((Integration.diagonal) (t 0)))).val
  rw [hb] at hd
  have hx := congrArg dagger (dagger_diag t)
  rw [dagger_twice] at hx
  rw [hd,← hx]

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem normalized_triple (i : SimpleIndex D) :
    let E := velocity (C.pin i.val)
    let Y := velocity ((lines C).v i)
    IsSl2Triple ⁅E,Y⁆ E Y := by
  let E := velocity (C.pin i.val)
  let Y := velocity ((lines C).v i)
  let Z := E*Y-Y*E
  have h : Z * E - E * Z = (2 : ℂ) • E := fixed_twice C i
  have k : Z * Y = Y * Z - (2 : ℂ) • Y := (lines_normalized C i).2
  change IsSl2Triple Z E Y
  refine ⟨?_,rfl,?_,?_⟩
  · intro e
    rw [e,Matrix.zero_mul,Matrix.mul_zero,sub_zero] at h
    exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (velocity_nonzero (pinned_positive (C := C) i))) h.symm
  · simpa only [LieRing.of_associative_ring_bracket,two_smul] using h
  · rw [LieRing.of_associative_ring_bracket,k,two_smul,two_smul]
    abel

theorem integrated (i : SimpleIndex D) :
    ∃ φ : RankOne →* GLPoints m ℂ, (∀ z, φ (elementary z) = C.pin i.val z) ∧
      ∀ z, φ (negative z) = (lines C).v i z := by
  obtain ⟨φ,he,hf⟩ := triple_integrate (pinned_positive (C := C) i) ((lines C).root i)
    (a := 1) (by rw [one_smul]; exact normalized_triple C i)
  exact ⟨φ,he,fun z => by rw [hf,one_mul]⟩

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)

theorem adj_prod {H : Square m} {a b : RankOne} (ha : adjointAt φ H a)
    (hb : adjointAt φ H b) : adjointAt φ H (a*b) := by
  unfold adjointAt at *
  rw [dagger_mul,map_mul,map_mul,Units.val_mul,Units.val_mul,star_mul,
    Matrix.mul_assoc,ha,← Matrix.mul_assoc,hb,Matrix.mul_assoc]

def three : Set RankOne := {s | s = leftRot ∨ s = rightRot ∨ s = (Integration.diagonal) Reynolds.rotation}

theorem three_ok (s : RankOne) (hs : s ∈ three) : s ∈ compactRank := by
  rcases hs with rfl|rfl|rfl
  · exact left_ok
  · exact right_ok
  simpa using diag_lattice 1

theorem three_adj (H : Square m) (hp : polynomialRoots φ)
    (h : ∀ s ∈ three, φ s ∈ isometries H) : adjointAt φ H (elementary 1) := by
  have hd := adj_diagonal φ H hp (h _ (Or.inr (Or.inr rfl)))
  have hl := rotated_adj φ H _ left_ok (h _ (Or.inl rfl))
  have hr := rotated_adj φ H _ right_ok (h _ (Or.inr (Or.inl rfl)))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((1 : ℂ) / (7/12)) (by decide : 0 < 2)
  have hn : z ≠ 0 := by intro e;rw [e] at hz;norm_num at hz
  let a := Units.mk0 z hn
  have he : (Integration.diagonal) a * Integration.upper (7/12) * ((Integration.diagonal) a)⁻¹ = elementary 1 := by
    rw [diagUpper]
    change Integration.upper (z^2 * _) = _
    rw [hz,div_mul_cancel₀ _ (by norm_num : (7/12 : ℂ) ≠ 0)]
    rfl
  rw [← he,← map_inv,← boost]
  exact adj_prod φ (adj_prod φ (hd _) (adj_prod φ (adj_prod φ hl (hd _)) hr)) (hd _)

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

def rankLift (i : SimpleIndex D) := (integrated C i).choose

theorem rank_upper (i : SimpleIndex D) (z : ℂ) :
    rankLift C i (elementary z) = C.pin i.val z := (integrated C i).choose_spec.1 z

theorem rank_lower (i : SimpleIndex D) (z : ℂ) :
    rankLift C i (dagger (elementary (star z))) = (lines C).v i z := by
  rw [dagger_elementary]
  exact (integrated C i).choose_spec.2 z

theorem rank_poly (i : SimpleIndex D) : polynomialRoots (rankLift C i) := by
  unfold polynomialRoots
  simp only [rank_upper,rank_lower]
  exact ⟨(pinned_positive (C := C) i).2.2.2.2.1,((lines C).root i).2.2.2.2.1⟩

def rotations : Set (GLPoints m ℂ) :=
  {g | ∃ (i : SimpleIndex D) (s : RankOne), s ∈ three ∧ rankLift C i s = g}

theorem finite_rotations : (rotations C).Finite := by
  have := finite_simple D
  have h : three.Finite := by
    change ({leftRot,rightRot,Integration.diagonal Reynolds.rotation} : Set RankOne).Finite
    simp
  refine (Set.finite_iUnion fun i => h.image (rankLift C i)).subset ?_
  rintro _ ⟨i,s,hs,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,s,hs,rfl⟩

def BoundedRotations : Prop := Uniform (Subgroup.closure (rotations C))

theorem velocity_from_rotations (h : BoundedRotations C) : SimpleVelocity C := by
  obtain ⟨H,hp,he⟩ := bounded_gram _ h
  apply (metric_iff_velocity C).mp
  refine ⟨H,hp,fun i => ?_⟩
  have ha := three_adj _ H (rank_poly C i)
    (fun s hs => he (Subgroup.subset_closure ⟨i,s,hs,rfl⟩))
  have e := rank_lower C i 1
  rw [star_one] at e
  unfold adjointAt at ha
  rw [rank_upper,e] at ha
  exact ha

theorem rotations_iff_velocity : BoundedRotations C ↔ SimpleVelocity C := by
  refine ⟨velocity_from_rotations C,fun h => ?_⟩
  obtain ⟨H,hp,he⟩ := (metric_iff_velocity C).mpr h
  obtain ⟨P,hP⟩ := gram_basis hp
  have hi : Subgroup.closure (rotations C) ≤ isometries H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,s,hs,rfl⟩
    have e := rank_lower C i 1
    rw [star_one] at e
    have ha : adjointAt (rankLift C i) H (elementary 1) := by
      unfold adjointAt
      rw [rank_upper,e]
      exact he i
    exact gram_invariant _ hp.isHermitian (adjoint_one _ (rank_poly C i) ha) s
      (Matrix.mem_unitaryGroup_iff'.mpr (three_ok s hs))
  exact conjugated_bound P _ (fun g hg => preserves_of_gram _ _ hP (hi hg))

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)

open Matrix.SpecialLinearGroup
theorem explicit_cell (s : SL) (h : s.val 1 0 ≠ 0) :
    s = Integration.upper ((s.val 0 0 - 1) / s.val 1 0) * lower (s.val 1 0) * Integration.upper ((s.val 1 1 - 1) / s.val 1 0) := by
  have hd := s.property
  rw [Matrix.det_fin_two] at hd
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Integration.upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply] <;>
    field_simp <;> ring_nf
  linear_combination -hd

theorem cell_cont (hp : polynomialRoots φ) (s : SL) (h : s.val 1 0 ≠ 0) :
    ContinuousAt (fun x => (φ x).val) s := by
  have hu : Continuous (fun z => (φ (Integration.upper z)).val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨p,he⟩ := hp.1 i j
    change Continuous (fun z => (φ (elementary z)).val i j)
    simp_rw [he]
    exact p.continuous
  have hl : Continuous (fun z => (φ (lower z)).val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨p,he⟩ := hp.2 i j
    simp only [dagger_elementary] at he
    change Continuous (fun z => (φ (negative z)).val i j)
    change ∀ z, (φ (negative z)).val i j = p.eval z at he
    simp_rw [he]
    exact p.continuous
  have hc (i j : Fin 2) : Continuous (fun x : SL => x.val i j) := by fun_prop
  have ha := ((hc 0 0).continuousAt.sub (continuousAt_const (y := (1 : ℂ)))).div (hc 1 0).continuousAt h
  have hb := ((hc 1 1).continuousAt.sub (continuousAt_const (y := (1 : ℂ)))).div (hc 1 0).continuousAt h
  refine ((hu.continuousAt.comp ha).mul (hl.continuousAt.comp (hc 1 0).continuousAt) |>.mul
    (hu.continuousAt.comp hb)).congr ?_
  filter_upwards [(hc 1 0).continuousAt.eventually_ne h] with x hx
  conv => rhs;rw [explicit_cell x hx,map_mul,map_mul,Units.val_mul,Units.val_mul]
  rfl

theorem rank_cont (hp : polynomialRoots φ) : Continuous (fun x => (φ x).val) := by
  rw [continuous_iff_continuousAt]
  intro x
  let a := lower 1 * x⁻¹
  have he : (a*x).val 1 0 ≠ 0 := by
    simp [a,lower,transvection_coe]
  have h := cell_cont φ hp _ he
  have hc : ContinuousAt (fun y => a*y) x := continuousAt_const.mul continuousAt_id
  have h' : ContinuousAt (fun y => (φ a⁻¹).val * (φ (a*y)).val) x :=
    continuousAt_const.mul (h.comp hc)
  simpa only [map_inv,map_mul,Units.val_mul,Units.inv_mul_cancel_left] using h'

theorem compact_rank : IsCompact (compactSL : Set SL) := by
  let A : Set (Matrix (Fin 2) (Fin 2) ℂ) := {M | ∀ i j, M i j ∈ Metric.closedBall 0 1}
  have hk : IsCompact A := isCompact_pi_infinite (fun _ =>
    isCompact_pi_infinite (fun _ => isCompact_closedBall (0 : ℂ) 1))
  have hc : IsClosed {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hs : Topology.IsClosedEmbedding (fun u : SL => u.val) := hc.isClosedEmbedding_subtypeVal
  apply (hs.isCompact_preimage hk).of_isClosed_subset
  · exact isClosed_eq (continuous_subtype_val.matrix_conjTranspose.mul continuous_subtype_val)
      continuous_const
  intro x hx i j
  simpa using su_bound ⟨x,hx⟩ i j

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open ResearchSupport.Defs.Ramanujan.C3.Specialization
variable (φ : RankOne →* GLPoints m ℂ)

theorem bound_rank (hp : polynomialRoots φ) : Uniform (compactSL.map φ) := by
  have h (i j : Fin m) : ∃ b, ∀ x ∈ compactSL, ‖(φ x).val i j‖ ≤ b := by
    have hc : Continuous (fun x => (φ x).val i j) := by
      have := rank_cont φ hp
      exact (continuous_apply j).comp ((continuous_apply i).comp this)
    exact compact_rank.exists_bound_of_continuousOn hc.continuousOn
  choose b hb using h
  refine ⟨∑ i, ∑ j, |b i j|,?_⟩
  rintro _ ⟨x,hx,rfl⟩ i j
  refine ((hb i j x hx).trans (le_abs_self _)).trans ?_
  apply le_trans (Finset.single_le_sum (f := fun k => |b i k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun k => ∑ l, |b k l|)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)

theorem individual (i : SimpleIndex D) :
    ∃ H : Square m, H.PosDef ∧ (velocity (C.pin i.val))ᴴ * H =
      H * velocity ((lines C).v i) := by
  obtain ⟨H,hp,he⟩ := bounded_gram _ (bound_rank _ (rank_poly C i))
  have ha := three_adj _ H (rank_poly C i)
    (fun s hs => he ⟨s,three_ok s hs,rfl⟩)
  have h (z : ℂ) := adjoint_one _ (rank_poly C i) ha (star z)
  obtain ⟨P,hP⟩ := hp.isUnit
  have e : adjRoot P (C.pin i.val) = (lines C).v i := by
    funext z
    change dag P _ = _
    apply dag_eq
    have hz := h z
    unfold adjointAt at hz
    rw [rank_upper,rank_lower] at hz
    rw [hP]
    exact hz
  have heq := adjRoot_pair P (pinned_positive (C := C) i)
    (by rw [e];exact (lines C).root i)
  rw [e,hP] at heq
  exact ⟨H,hp,heq⟩

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p}

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm

open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

theorem small_velocity [Subsingleton (SimpleIndex D)] : SimpleVelocity C := by
  cases isEmpty_or_nonempty (SimpleIndex D) with
  | inl h => exact ⟨1,Matrix.PosDef.one,fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨H,hp,he⟩ := individual C i
    exact ⟨H,hp,fun j => (Subsingleton.elim i j) ▸ he⟩

theorem small_polar [Subsingleton (SimpleIndex D)] (q : PlaceLift v) : LeviPolar C q :=
  aligned_polar C (Specialization.alignment (Specialization.extension C)) (small_velocity C) q

theorem rotation_polar (h : BoundedRotations C) (q : PlaceLift v) : LeviPolar C q :=
  aligned_polar C (Specialization.alignment (Specialization.extension C)) (velocity_from_rotations C h) q

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

def KernelProjection (Y P : Square m) : Prop :=
  Y * P = 0 ∧ ∀ v, Y *ᵥ v = 0 → P *ᵥ v = v

theorem idempotent {Y P : Square m} (h : KernelProjection Y P) : P * P = P := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec]
  apply h.2
  rw [Matrix.mulVec_mulVec,h.1,Matrix.zero_mulVec]

theorem projection_singular {Y P : Square m} (h : KernelProjection Y P) (hy : Y ≠ 0) :
    P.det = 0 := by
  by_contra hn
  obtain ⟨p,rfl⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hn)
  apply hy
  have e := congrArg (fun X : Square m => X * (p⁻¹).val) h.1
  simpa only [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one,Matrix.zero_mul] using e

theorem sum_invertible {Y P : Square m} (h : KernelProjection Y P) (hc : P * Y = 0) :
    (Y+P).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  have e : P * (Y+P) = P := by rw [Matrix.mul_add,hc,idempotent h,zero_add]
  have hp := congrArg (fun x => P *ᵥ x) he
  simp only [Matrix.mulVec_mulVec,e] at hp
  rw [Matrix.add_mulVec,Matrix.add_mulVec,hp] at he
  have hz : Y *ᵥ (v-w) = 0 := by rw [Matrix.mulVec_sub,add_right_cancel he,sub_self]
  apply sub_eq_zero.mp
  rw [← h.2 _ hz,Matrix.mulVec_sub,hp,sub_self]

def block (P X : Square m) := P + (1-P)*X

theorem block_product (P X Y : Square m) (hp : P*P = P) (hc : P*X = X*P) :
    block P (X*Y) = block P X * block P Y := by
  have h : (1-P)*P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  have h' : P*(1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have hx : (1-P)*X*P = 0 := by rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,h,Matrix.zero_mul]
  unfold block
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hp,hx,zero_add,← Matrix.mul_assoc P,h',
    Matrix.zero_mul,add_zero,← Matrix.mul_assoc _ (1-P),Matrix.mul_sub,Matrix.mul_one,hx,
    sub_zero,Matrix.mul_assoc]

theorem det_block_mul (P X Y : Square m) (hp : P*P=P) (hc : P*X=X*P) :
    ‖(block P (X*Y)).det‖ = ‖(block P X).det‖ * ‖(block P Y).det‖ := by
  rw [block_product P X Y hp hc,Matrix.det_mul,norm_mul]

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

theorem scaled_limit (h : ¬ Uniform L) :
    ∃ (g : ℕ → L) (s : ℕ → ℝ) (Y : Square m), Y ≠ 0 ∧
      Tendsto s atTop (𝓝 0) ∧ Tendsto (fun n => s n • (g n).val.val) atTop (𝓝 Y) := by
  have he (n : ℕ) : ∃ a : L, (n : ℝ) < ‖a.val.val‖ := by
    by_contra! hn
    exact h ⟨n,fun x hx _ _ => (Matrix.norm_apply_le_norm _).trans (hn ⟨x,hx⟩)⟩
  choose a ha using he
  let s (n : ℕ) := ‖(a n).val.val‖⁻¹
  let y (n : ℕ) := s n • (a n).val.val
  have ht : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun n => (ha n).le) tendsto_natCast_atTop_atTop)
  have hy (n : ℕ) : y n ∈ Metric.sphere (0 : Square m) 1 := by
    have hp := lt_of_le_of_lt (Nat.cast_nonneg n) (ha n)
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [y,s,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hp.ne']
  obtain ⟨Y,hY,b,hb,he⟩ := (isCompact_sphere (0 : Square m) 1).tendsto_subseq hy
  refine ⟨a ∘ b,s ∘ b,Y,?_,ht.comp hb.tendsto_atTop,he⟩
  intro e
  simp [e] at hY

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable (g : ℕ → L) (s : ℕ → ℝ) (Y : Square m)
  (hs : Tendsto s atTop (𝓝 0))
  (hy : Tendsto (fun n => s n • (g n).val.val) atTop (𝓝 Y))

include hy in
theorem limit_comm (P : Square m) (hc : ∀ x ∈ L, P * x.val = x.val * P) :
    P * Y = Y * P := by
  refine tendsto_nhds_unique (tendsto_const_nhds.mul hy) ((hy.mul tendsto_const_nhds).congr ?_)
  intro n
  rw [Matrix.smul_mul,Matrix.mul_smul,hc _ (g n).property]

include hy hs in
theorem limit_det (P : Square m) (hp : KernelProjection Y P)
    (hc : ∀ x ∈ L, P * x.val = x.val * P)
    (hd : ∀ x ∈ L, ‖(block P x.val).det‖ = 1) : Y = 0 := by
  by_contra hn
  have e := (limit_comm g s Y hy P hc).trans hp.1
  have ht : Continuous (fun T => ‖(block P T).det‖) := by
    unfold block
    exact (continuous_const.add (continuous_const.mul continuous_id)).matrix_det.norm
  have h : ‖(block P Y).det‖ = ‖(block P ((0 : ℝ) • 1)).det‖ := by
    refine tendsto_nhds_unique (ht.continuousAt.tendsto.comp hy)
      ((ht.continuousAt.tendsto.comp (hs.smul tendsto_const_nhds)).congr ?_)
    intro n
    simp only [Function.comp_apply]
    have c : P * (s n • (1 : Square m)) = (s n • (1 : Square m)) * P := by
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    have a := det_block_mul _ _ (g n).val.val (idempotent hp) c
    rw [Matrix.smul_mul,Matrix.one_mul,hd _ (g n).property,mul_one] at a
    exact a.symm
  rw [zero_smul,block,block,Matrix.mul_zero,add_zero,projection_singular hp hn,norm_zero,
    Matrix.sub_mul,Matrix.one_mul,e,sub_zero,add_comm P,norm_eq_zero] at h
  exact sum_invertible hp e h

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable (P : Square m) (hp : P * P = P)

theorem block_one : ‖(block P 1).det‖ = 1 := by
  rw [block,Matrix.mul_one,add_sub_cancel,Matrix.det_one,norm_one]

include hp in
theorem det_bounded (U : Subgroup (GLPoints m ℂ)) (hu : Uniform U)
    (x : GLPoints m ℂ) (hx : x ∈ U) (hc : P * x.val = x.val * P) :
    ‖(block P x.val).det‖ ≤ 1 := by
  obtain ⟨R,hR⟩ := hu
  have := compact_bound U R hR
  have ht : Continuous (fun g : U.topologicalClosure => (block P g.val.val).det) := by
    have ha : Continuous (fun g : U.topologicalClosure => g.val.val) :=
      Units.continuous_val.comp continuous_subtype_val
    unfold block
    exact (continuous_const.add (continuous_const.mul ha)).matrix_det
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn ht.continuousOn
  have e (n : ℕ) : ‖(block P (x^n).val).det‖ = ‖(block P x.val).det‖ ^ n := by
    induction n with
    | zero => rw [pow_zero,Units.val_one,block_one,pow_zero]
    | succ n ih => rw [pow_succ',Units.val_mul,det_block_mul _ _ _ hp hc,ih,pow_succ']
  by_contra! hn
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt b hn
  rw [← e] at h
  exact (hb ⟨x^n,U.le_topologicalClosure (U.pow_mem hx n)⟩ (Set.mem_univ _)).not_gt h

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

abbrev mixed := Subgroup.closure (rotations C)

theorem mixed_det (P : Square m) (hp : P * P = P)
    (hc : ∀ x ∈ mixed C, P * x.val = x.val * P) :
    ∀ x ∈ mixed C, ‖(block P x.val).det‖ = 1 := by
  intro x hx
  induction hx using Subgroup.closure_induction with
  | one => exact block_one P
  | mul x y hx hy ix iy =>
    rw [Units.val_mul,det_block_mul _ _ _ hp (hc x hx),ix,iy,mul_one]
  | inv x hx ih =>
    have h := det_block_mul _ _ ((x⁻¹).val) hp (hc x hx)
    rw [Units.mul_inv,block_one,ih,one_mul] at h
    exact h.symm
  | mem x hx =>
    have h := Subgroup.subset_closure hx
    have hi := (mixed C).inv_mem h
    obtain ⟨i,s,hs,rfl⟩ := hx
    let U := AmbientModels.compactSL.map (rankLift C i)
    have hu : rankLift C i s ∈ U := ⟨s,three_ok s hs,rfl⟩
    have hb := bound_rank _ (rank_poly C i)
    have e := det_block_mul _ _ ((rankLift C i s)⁻¹).val hp (hc _ h)
    rw [Units.mul_inv,block_one] at e
    apply le_antisymm (det_bounded _ hp U hb _ hu (hc _ h))
    exact e.le.trans (mul_le_of_le_one_right (norm_nonneg _)
      (det_bounded _ hp U hb _ (U.inv_mem hu) (hc _ hi)))

def CompactOrbit (L : Subgroup (GLPoints m ℂ)) (X : Square m) : Prop :=
  ∃ K : Set (Square m), IsCompact K ∧ ∀ g ∈ L, g.val * X * (g⁻¹).val ∈ K

private theorem countable_norm (E : Type) [NormedAddCommGroup E] : FirstCountableTopology E :=
  inferInstance

theorem orbit_intertwine (g : ℕ → L) (s : ℕ → ℝ) (Y : Square m)
    (hy : Tendsto (fun n => s n • (g n).val.val) atTop (𝓝 Y))
    (X : Square m) (hx : CompactOrbit L X) : ∃ Z, Y * X = Z * Y := by
  have : FirstCountableTopology (Square m) := countable_norm _
  obtain ⟨K,hK,h⟩ := hx
  obtain ⟨Z,_,b,hb,hz⟩ := hK.tendsto_subseq (fun n => h _ (g n).property)
  have he := hy.comp hb.tendsto_atTop
  refine ⟨Z,tendsto_nhds_unique (he.mul tendsto_const_nhds) ((hz.mul he).congr ?_)⟩
  intro i
  simp only [Function.comp_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {J : Subgroup (End ℂ V)ˣ} (P : End ℂ V)
  (b : Dual ℂ (regularTuples J 1))

def sample (J : Subgroup (End ℂ V)ˣ) (l : Dual ℂ (End ℂ V)) :
    regularTuples J 1 :=
  ⟨fun x => l (Integration.conjMap (x 0).val P),
    ((matrix_direct.mul (matrix_const P)).mul matrix_inverse) l⟩

def meanFunctional : Dual ℂ (Dual ℂ (End ℂ V)) where
  toFun l := b (sample P J l)
  map_add' := by
    intro l k
    rw [← map_add]
    rfl
  map_smul' := by
    intro c l
    rw [RingHom.id_apply,← map_smul]
    rfl

def conjugateAverage : End ℂ V :=
  (Module.evalEquiv ℂ _).symm (meanFunctional P b)

theorem average_eval (l : Dual ℂ (End ℂ V)) :
    l (conjugateAverage P b) = b (sample P J l) :=
  Module.apply_evalEquiv_symm_apply ℂ _ l (meanFunctional P b)

theorem sample_const (hb : b 1 = 1) (l : Dual ℂ (End ℂ V)) (c : ℂ)
    (h : ∀ g : J, l (Integration.conjMap g.val P) = c) :
    l (conjugateAverage P b) = c := by
  have e : sample P J l = c • 1 := by
    apply Subtype.ext
    funext x
    change l (Integration.conjMap (x 0).val P) = c * 1
    rw [h,mul_one]
  rw [average_eval,e,map_smul,hb,smul_eq_mul,mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {J : Subgroup (End ℂ V)ˣ} (P : End ℂ V)
  (b : Dual ℂ (regularTuples J 1))

theorem average_comm (hi : ∀ g : J, ∀ f, b (doubleShift g 1 f) = b f)
    (g : J) : Integration.conjMap g.val (conjugateAverage P b) = conjugateAverage P b := by
  apply (Module.evalEquiv ℂ (End ℂ V)).injective
  apply LinearMap.ext
  intro l
  change (l.comp (Integration.conjMap g.val)) (conjugateAverage P b) =
    l (conjugateAverage P b)
  rw [average_eval,average_eval,← hi g (sample P J l)]
  apply congrArg b
  apply Subtype.ext
  funext x
  change l (Integration.conjMap g.val (Integration.conjMap (x 0).val P)) =
    l (Integration.conjMap (g*x 0*1).val P)
  rw [Integration.conj_mul,mul_one,Subgroup.coe_mul]

def readVec (l : Dual ℂ V) (v : V) : Dual ℂ (End ℂ V) where
  toFun X := l (X v)
  map_add' := by intro X Y;simp
  map_smul' := by intro c X;simp

theorem algebraic_split (hd : SplitFiniteTranslations J J 1) (U : Submodule ℂ V)
    (hs : ∀ g : J, ∀ x ∈ U, g.val.val x ∈ U) :
    ∃ A : End ℂ V, (∀ x, A x ∈ U) ∧ (∀ x ∈ U, A x = x) ∧
      ∀ g : J, A * g.val.val = g.val.val * A := by
  obtain ⟨R,hR,hf⟩ := lin_projection U
  obtain ⟨a,ha,hi⟩ := invariant_average hd
  refine ⟨conjugateAverage R a,?_,?_,?_⟩
  · intro x
    by_contra hn
    obtain ⟨l,hl,hz⟩ := separate_one hn
    have e := sample_const R a ha (readVec l x) 0 (fun g => hz _ (hs g _ (hR _)))
    exact one_ne_zero (hl.symm.trans e)
  · intro x hx
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro l
    refine sample_const R a ha (readVec l x) (l x) ?_
    intro g
    change l (g.val.val (R ((g.val⁻¹).val x))) = _
    have hm : (g.val⁻¹).val x ∈ U := hs g⁻¹ _ hx
    rw [hf _ hm]
    change l ((g.val.val * (g.val⁻¹).val) x) = _
    rw [Units.mul_inv];rfl
  intro g
  have h := average_comm R a (fun u => hi u u.property) g
  rw [conj_apply] at h
  conv => lhs;rw [← h, mul_assoc,Units.inv_mul,mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def pureFrame (B : MatrixFrame F m) : MatrixFrame F m where
  G := B.J
  J := B.J
  sub := le_rfl
  closed := B.closed
  normal := fun u hu g hg => B.normal u (B.sub hu) g hg
  Delta := Unit
  groupDelta := inferInstance
  finiteDelta := inferInstance
  proj := 1
  kernel := fun g => ⟨fun _ => g.property,fun _ => rfl⟩
  action := 1
  locallyConstant := by rw [MonoidHom.ker_one];exact isOpen_univ

theorem pure_split (D : BasedDual G B r) : SplitFiniteTranslations B.J B.J 1 :=
  (torus_single_trace (B := pureFrame B) D.target D.red).pair.split 1

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem kernel_project (D : BasedDual G B r) (Y : Square m)
    (h : ∀ x ∈ neutral B, ∀ v, Y *ᵥ v = 0 → Y *ᵥ (x.val *ᵥ v) = 0) :
    ∃ P, KernelProjection Y P ∧ ∀ x ∈ neutral B, P * x.val = x.val * P := by
  let E : Square m ≃ₐ[ℂ] End ℂ (Fin m → ℂ) := Matrix.toLinAlgEquiv'
  let W := LinearMap.ker (E Y)
  have hs (g : B.J) (x : Fin m → ℂ) (hx : x ∈ W) : g.val.val x ∈ W := by
    let a := (asGL m).symm g.val
    have ha : asGL m a = g.val := (asGL m).apply_symm_apply _
    have hb : a ∈ neutral B := by change asGL m a ∈ B.J;rw [ha];exact g.property
    rw [← ha]
    exact h a hb x hx
  obtain ⟨P,hp,hf,hc⟩ := algebraic_split (pure_split D) W hs
  refine ⟨E.symm P,⟨?_,?_⟩,?_⟩
  · apply E.injective
    rw [map_mul,E.apply_symm_apply,map_zero]
    exact LinearMap.ext hp
  · intro v hv
    change E (E.symm P) v = v
    rw [E.apply_symm_apply]
    exact hf v hv
  intro x hx
  apply E.injective
  rw [map_mul,map_mul,E.apply_symm_apply]
  exact hc ⟨asGL m x,hx⟩

theorem mixed_sub : mixed C ≤ neutral B := by
  rw [mixed,Subgroup.closure_le]
  rintro _ ⟨i,s,hs,rfl⟩
  have h : ∀ z, rankLift C i (negative z) = (lines C).v i z :=
    (integrated C i).choose_spec.2
  exact pair_range (rankLift C i) (rank_upper C i) h (neutral B)
    ((pinned_positive (C := C) i).2.2.2.1) (((lines C).root i).2.2.2.1) ⟨s,rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open NormedSpace
abbrev V147 (m : ℕ) := Fin m → ℂ

def fromCLM : (V147 m →L[ℂ] V147 m) →ₐ[ℂ] Square m :=
  Matrix.toLinAlgEquiv'.symm.toAlgHom.comp
    ({ toFun := fun x => x.toLinearMap
       map_zero' := rfl
       map_one' := rfl
       map_add' := fun _ _ => rfl
       map_mul' := fun _ _ => rfl
       commutes' := fun _ => rfl } : (V147 m →L[ℂ] V147 m) →ₐ[ℂ] End ℂ (V147 m))

theorem exponential_closed (S : Subalgebra ℂ (Square m)) (X : Square m) (hx : X ∈ S)
    (z : ℂ) : (expMatrix X z).val ∈ S := by
  let R := S.comap (fromCLM (m := m))
  have he : toOp (lin X) ∈ R := by
    change Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' X) ∈ S
    rwa [AlgEquiv.symm_apply_apply]
  have hc : IsClosed (R : Set (V147 m →L[ℂ] V147 m)) :=
    R.toSubmodule.isClosed_of_finiteDimensional
  have h := NormedSpace.exp_mem (R := ℂ) hc (R.smul_mem he z)
  have e : (expMatrix X z).val = fromCLM (exp (z • toOp (lin X))) := by
    apply Matrix.toLinAlgEquiv'.injective
    change lin (expMatrix X z).val = Matrix.toLinAlgEquiv' (Matrix.toLinAlgEquiv'.symm (expLine (lin X) z))
    rw [exp_lin,AlgEquiv.apply_symm_apply]
  rw [e]
  exact h

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration  Filter Topology
open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

def algebraGroup (S : Subalgebra ℂ (Square m)) : Subgroup (GLPoints m ℂ) where
  carrier := {g | g.val ∈ S ∧ (g⁻¹).val ∈ S}
  one_mem' := by simp [S.one_mem]
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq,mul_inv_rev,Units.val_mul,Units.val_mul]
    exact ⟨S.mul_mem hx.1 hy.1,S.mul_mem hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq,inv_inv]
    exact ⟨hx.2,hx.1⟩

theorem algebra_lie {J : Subgroup (GLPoints m ℂ)} (hc : ZClosed J) (hi : ZIrreducible J)
    (S : Subalgebra ℂ (Square m)) (h : lieSpace J ≤ S.toSubmodule) :
    ∀ g ∈ J, g.val ∈ S := by
  let U := J ⊓ algebraGroup S
  have he : J ≤ zHull U := by
    apply subgroup_of_lie J _ hc hi (zHull_closed _) (zHull_le hc inf_le_left)
    intro X hx
    apply curve_lie _ (expMatrix X) _ (exp_at_zero X) (exp_inverse X) X (expMatrix_deriv X)
    intro z
    refine le_zHull U ⟨subgroup_exp hc hx z,exponential_closed S X (h hx) z,?_⟩
    rw [exp_inverse]
    exact exponential_closed S X (h hx) _
  intro g hg
  have ht : g.val - 1 ∈ S := closed_linear_test U S.toSubmodule
    (fun x hx => S.sub_mem hx.2.1 S.one_mem) g (he hg)
  simpa using S.add_mem ht S.one_mem

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def intertwining (Y : Square m) : Subalgebra ℂ (Square m) :=
  { carrier := {X | ∃ Z, Y*X = Z*Y}, add_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [Matrix.mul_add,ha,hb,Matrix.add_mul]⟩
    one_mem' := ⟨1,by rw [Matrix.mul_one,Matrix.one_mul]⟩
    zero_mem' := ⟨0,by rw [Matrix.mul_zero,Matrix.zero_mul]⟩
    mul_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a*b,by rw [← Matrix.mul_assoc,ha,Matrix.mul_assoc,hb,Matrix.mul_assoc]⟩
    algebraMap_mem' c := ⟨algebraMap ℂ (Square m) c,(Algebra.commutes c Y).symm⟩ }

def BoundedAdjoint : Prop :=
  ∀ X ∈ lieSpace (neutral B), CompactOrbit (mixed C) X

theorem bounded_of_adjoint (h : BoundedAdjoint C) : BoundedRotations C := by
  by_contra hn
  obtain ⟨g,s,Y,hY,hs,hy⟩ := scaled_limit (L := mixed C) hn
  have ht : lieSpace (neutral B) ≤ (intertwining Y).toSubmodule :=
    fun X hx => orbit_intertwine g s Y hy X (h _ hx)
  have hk (x : GLPoints m ℂ) (hx : x ∈ neutral B) (v : Fin m → ℂ) (hv : Y *ᵥ v = 0) :
      Y *ᵥ (x.val *ᵥ v) = 0 := by
    obtain ⟨Z,hz⟩ := algebra_lie D.red.1 D.red.2.1 (intertwining Y) ht x hx
    rw [Matrix.mulVec_mulVec,hz,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
  obtain ⟨P,hp,hc⟩ := kernel_project D Y hk
  have he : ∀ x ∈ mixed C, P * x.val = x.val * P := fun x hx => hc x (mixed_sub C hx)
  exact hY (limit_det g s Y hs hy P hp he (mixed_det C P (idempotent hp) he))

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration  Filter Topology
open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {J : Subgroup Aˣ} (P : A →ₗ[ℂ] A) (b : Dual ℂ (regularTuples J 1))

def adFunctional (x : A) : Dual ℂ (Dual ℂ A) where
  toFun l := b (averagedRead J P l x)
  map_add' := by
    intro l k
    rw [← map_add]
    rfl
  map_smul' := by
    intro c l
    rw [RingHom.id_apply,← map_smul]
    rfl

def avgRetraction : A →ₗ[ℂ] A where
  toFun x := (Module.evalEquiv ℂ _).symm (adFunctional P b x)
  map_add' := by
    intro x y
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro l
    change b (averagedRead J P l (x+y)) = b (averagedRead J P l x) + b (averagedRead J P l y)
    rw [map_add,map_add]
  map_smul' := by
    intro c x
    rw [RingHom.id_apply,← map_smul]
    congr 1
    apply LinearMap.ext
    intro l
    change b (averagedRead J P l (c • x)) = c • b (averagedRead J P l x)
    rw [map_smul,map_smul]

theorem eval_ret (x : A) (l : Dual ℂ A) :
    l (avgRetraction P b x) = b (averagedRead J P l x) :=
  Module.apply_evalEquiv_symm_apply ℂ _ l (adFunctional P b x)

theorem equiv_ret (hi : ∀ g : J, ∀ f, b (doubleShift g 1 f) = b f)
    (g : J) (x : A) :
    avgRetraction P b (Integration.conjMap g.val x) =
      Integration.conjMap g.val (avgRetraction P b x) := by
  apply (Module.evalEquiv ℂ A).injective
  apply LinearMap.ext
  intro l
  change l (avgRetraction P b _) = (l.comp (Integration.conjMap g.val)) (avgRetraction P b x)
  rw [eval_ret,eval_ret,← hi g (averagedRead J P l _)]
  apply congrArg b
  apply Subtype.ext
  funext y
  change l (Integration.conjMap (g*y 0*1).val (P (Integration.conjMap ((g*y 0*1).val⁻¹)
    (Integration.conjMap g.val x)))) =
      l (Integration.conjMap g.val (Integration.conjMap (y 0).val (P (Integration.conjMap (y 0).val⁻¹ x))))
  rw [mul_one,Subgroup.coe_mul,mul_inv_rev,Integration.conj_mul,mul_assoc,inv_mul_cancel,
    mul_one,Integration.conj_mul]

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {J : Subgroup Aˣ} (P : A →ₗ[ℂ] A) (b : Dual ℂ (regularTuples J 1))

theorem retract (hd : SplitFiniteTranslations J J 1) (W : Submodule ℂ A)
    (hs : ∀ g : J, ∀ x ∈ W, Integration.conjMap g.val x ∈ W) :
    ∃ R : A →ₗ[ℂ] A, (∀ x, R x ∈ W) ∧ (∀ x ∈ W, R x = x) ∧
      ∀ g : J, ∀ x, R (Integration.conjMap g.val x) = Integration.conjMap g.val (R x) := by
  obtain ⟨Q,hQ,hf⟩ := lin_projection W
  obtain ⟨a,ha,hi⟩ := invariant_average hd
  refine ⟨avgRetraction Q a,?_,?_,equiv_ret Q a (fun g => hi g g.property)⟩
  · intro x
    by_contra hn
    obtain ⟨l,hl,hz⟩ := separate_one hn
    have e : averagedRead J Q l x = 0 := by
      apply Subtype.ext
      funext y
      exact hz _ (hs (y 0) _ (hQ _))
    rw [eval_ret,e,map_zero] at hl
    exact zero_ne_one hl
  intro x hx
  apply (Module.evalEquiv ℂ A).injective
  apply LinearMap.ext
  intro l
  change l (avgRetraction Q a x) = l x
  have e : averagedRead J Q l x = l x • 1 := by
    apply Subtype.ext
    funext y
    change l (Integration.conjMap (y 0).val (Q (Integration.conjMap ((y 0).val⁻¹) x))) = l x * 1
    rw [hf (Integration.conjMap ((y 0).val⁻¹) x) (hs (y 0)⁻¹ x hx),Integration.conj_mul,
      mul_inv_cancel,mul_one]
    simp [conj_apply]
  rw [eval_ret,e,map_smul,ha,smul_eq_mul,mul_one]

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem split_directions (D : BasedDual G B r) (W : Submodule ℂ (Square m))
    (h : StableDirections B W) : ∃ R : Square m →ₗ[ℂ] Square m,
      (∀ X, R X ∈ W) ∧ (∀ X ∈ W, R X = X) ∧ StableDirections B (LinearMap.ker R) := by
  let E : Square m ≃ₐ[ℂ] End ℂ (Fin m → ℂ) := Matrix.toLinAlgEquiv'
  let V := W.map E.toLinearMap
  have eq (x : GLPoints m ℂ) (Y : Square m) :
      E (actMatrix x Y) = Integration.conjMap (asGL m x) (E Y) := by
    unfold actMatrix
    rw [map_mul,map_mul];rfl
  have hs (g : B.J) : ∀ X ∈ V, Integration.conjMap g.val X ∈ V := by
    rintro _ ⟨Y,hy,rfl⟩
    let x := (asGL m).symm g.val
    have he : asGL m x = g.val := (asGL m).apply_symm_apply _
    have hx : x ∈ neutral B := by change asGL m x ∈ B.J;rw [he];exact g.property
    exact ⟨_,h x hx Y hy,(eq x Y).trans (by rw [he];rfl)⟩
  obtain ⟨Q,hQ,hf,hc⟩ := retract (pure_split D) V hs
  let R := E.symm.toLinearMap.comp (Q.comp E.toLinearMap)
  refine ⟨R,?_,?_,?_⟩
  · intro X
    obtain ⟨Y,hY,he⟩ := hQ (E X)
    change E.symm (Q (E X)) ∈ W
    rw [← he]
    exact (E.symm_apply_apply Y).symm ▸ hY
  · intro X hx
    change E.symm (Q (E X)) = X
    rw [hf (E X) ⟨X,hx,rfl⟩,E.symm_apply_apply]
  intro x hx Y hy
  change E.symm (Q (E (actMatrix x Y))) = 0
  have h0 : Q (E Y) = 0 := E.symm.injective (by rw [map_zero]; exact hy)
  have h1 := hc ⟨asGL m x,hx⟩ (E Y)
  rw [h0,map_zero] at h1
  rw [eq,h1,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

variable {a : Weight r} {u : ℂ → GLPoints m ℂ}

def simpleVel (D : BasedDual G B r) : Set (Square m) :=
  {X | ∃ (b : Weight r) (x : ℂ → GLPoints m ℂ), SimpleWeight D.target D.borel b ∧
    (RootMap D.target (neutral B) b x ∨ RootMap D.target (neutral B) (-b) x) ∧ velocity x = X}

def rootAlgebra (D : BasedDual G B r) := Algebra.adjoin ℂ (simpleVel D)

theorem rootLie (h : RootMap D.target (neutral B) a u) :
    velocity u ∈ lieSpace (neutral B) :=
  root_velocity_lie (T := D.target) (Submodule.subset_span ⟨a,u,h,rfl⟩)

theorem root_closed (S : Subalgebra ℂ (Square m)) (h : RootMap D.target (neutral B) a u)
    (hs : velocity u ∈ S) (z : ℂ) : (u z).val ∈ S := by
  have he := nonzero_weight_root (T := D.target) (rootLie h)
    (velocity_nonzero h) _ h.1 (velocity_weight h)
  have e := line_unique h he 1 (by rw [exp_velocity,one_smul]) z
  rw [one_mul] at e
  rw [← e]
  exact exponential_closed S _ hs z

theorem root_in (hs : SimpleWeight D.target D.borel a)
    (h : RootMap D.target (neutral B) a u ∨ RootMap D.target (neutral B) (-a) u)
    (z : ℂ) : u z ∈ algebraGroup (rootAlgebra D) := by
  have hv : velocity u ∈ rootAlgebra D := Algebra.subset_adjoin ⟨a,u,hs,h,rfl⟩
  have aux {c : Weight r} (hu : RootMap D.target (neutral B) c u) :
      u z ∈ algebraGroup (rootAlgebra D) := by
    have hi : (u z)⁻¹ = u (-z) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← hu.2.2.1,add_neg_cancel,hu.2.1]
    exact ⟨root_closed _ hu hv _,by rw [hi]; exact root_closed _ hu hv _⟩
  exact h.elim aux aux

theorem torus_normal (D : BasedDual G B r) (t : SplitPoints r ℂ)
    (X : Square m) (h : X ∈ rootAlgebra D) : actMatrix (D.target.t t) X ∈ rootAlgebra D := by
  let g := D.target.t t
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    have hs : x ∈ rootAlgebra D := Algebra.subset_adjoin hx
    obtain ⟨b,v,_,hv,rfl⟩ := hx
    rcases hv with hv|hv <;> unfold actMatrix <;> rw [velocity_weight hv] <;>
      exact (rootAlgebra D).smul_mem hs _
  | algebraMap c =>
    unfold actMatrix
    rw [← Algebra.commutes,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
    exact (rootAlgebra D).algebraMap_mem _
  | add x y _ _ hx hy =>
    unfold actMatrix
    rw [Matrix.mul_add,Matrix.add_mul]
    exact (rootAlgebra D).add_mem hx hy
  | mul x y _ _ hx hy =>
    have e : actMatrix g (x*y) = actMatrix g x * actMatrix g y := by
      simp only [actMatrix,Matrix.mul_assoc,Units.inv_mul_cancel_left]
    rw [e]
    exact (rootAlgebra D).mul_mem hx hy

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration  Filter Topology
open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def movesInto (S : Subalgebra ℂ (Square m)) (x : GLPoints m ℂ) : Prop :=
  ∀ Y ∈ S, actMatrix x Y ∈ S

theorem move_both {S : Subalgebra ℂ (Square m)} {x y : GLPoints m ℂ}
    (hx : movesInto S x) (hy : movesInto S y) : movesInto S (x*y) := by
  intro Z hz
  have e : actMatrix (x*y) Z = actMatrix x (actMatrix y Z) := by
    simp only [actMatrix,mul_inv_rev,Units.val_mul,Matrix.mul_assoc]
  rw [e]
  exact hx _ (hy _ hz)

theorem stable_root_algebra (D : BasedDual G B r) :
    StableDirections B (rootAlgebra D).toSubmodule := by
  intro x hx
  rw [← based_generation D] at hx
  suffices movesInto (rootAlgebra D) x ∧ movesInto (rootAlgebra D) x⁻¹ from this.1
  induction hx using Subgroup.closure_induction with
  | one => simp [movesInto,actMatrix]
  | mul x y _ _ hx hy => rw [mul_inv_rev];exact ⟨move_both hx.1 hy.1,move_both hy.2 hx.2⟩
  | inv x _ hx => rw [inv_inv];exact hx.symm
  | mem x hx =>
    rcases hx with ⟨t,rfl⟩|⟨a,u,z,ha,hu,rfl⟩
    · rw [← map_inv]
      exact ⟨torus_normal D t,torus_normal D _⟩
    have hm (g : GLPoints m ℂ) (hg : g ∈ algebraGroup (rootAlgebra D)) :
        movesInto (rootAlgebra D) g := fun X hX =>
      (rootAlgebra D).mul_mem ((rootAlgebra D).mul_mem hg.1 hX) hg.2
    exact ⟨hm _ (root_in ha hu z),hm _ ((algebraGroup _).inv_mem (root_in ha hu z))⟩

theorem mixed_algebra : mixed C ≤ algebraGroup (rootAlgebra D) := by
  rw [mixed,Subgroup.closure_le]
  rintro _ ⟨i,s,_,rfl⟩
  have h : ∀ z, rankLift C i (negative z) = (lines C).v i z :=
    (integrated C i).choose_spec.2
  exact pair_range (rankLift C i) (rank_upper C i) h _
    (root_in i.property (Or.inl (pinned_positive (C := C) i)))
    (root_in i.property (Or.inr ((lines C).root i))) ⟨s,rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

def orbitAlgebra (L : Subgroup (GLPoints m ℂ)) : Subalgebra ℂ (Square m) :=
  { carrier := {X | CompactOrbit L X}, add_mem' := by
      rintro x y ⟨K,hk,hx⟩ ⟨M,hm,hy⟩
      refine ⟨_,(hk.prod hm).image (continuous_fst.add continuous_snd),fun g hg => ?_⟩
      rw [Matrix.mul_add,Matrix.add_mul]
      exact ⟨(g.val*x*(g⁻¹).val,g.val*y*(g⁻¹).val),⟨hx g hg,hy g hg⟩,rfl⟩
    zero_mem' := ⟨{0},isCompact_singleton,by intro g _;simp⟩
    one_mem' := ⟨{1},isCompact_singleton,by intro g _;simp⟩
    algebraMap_mem' c := by
      refine ⟨{algebraMap ℂ (Square m) c},isCompact_singleton,fun g _ => ?_⟩
      rw [← Algebra.commutes,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
      rfl
    mul_mem' := by
      rintro x y ⟨K,hk,hx⟩ ⟨M,hm,hy⟩
      refine ⟨_,(hk.prod hm).image (continuous_fst.mul continuous_snd),fun g hg => ?_⟩
      refine ⟨(g.val*x*(g⁻¹).val,g.val*y*(g⁻¹).val),⟨hx g hg,hy g hg⟩,?_⟩
      change g.val*x*(g⁻¹).val * (g.val*y*(g⁻¹).val) = _
      simp only [Matrix.mul_assoc,Units.inv_mul_cancel_left] }

theorem compact_comm {Y : Square m} (h : ∀ g ∈ L, Commute Y g.val) : CompactOrbit L Y := by
  refine ⟨{Y},isCompact_singleton,fun g hg => ?_⟩
  rw [← (h g hg).eq,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  rfl

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem central_part (D : BasedDual G B r) (X : Square m) (hx : X ∈ lieSpace (neutral B)) :
    ∃ A ∈ rootAlgebra D, ∀ Y ∈ rootAlgebra D, Commute (X-A) Y := by
  obtain ⟨R,hR,hf,hk⟩ := split_directions D _ (stable_root_algebra D)
  have hz : X - R X ∈ LinearMap.ker R := by
    rw [LinearMap.mem_ker,map_sub,hf _ (hR X),sub_self]
  refine ⟨R X,hR X,?_⟩
  intro Y hY
  induction hY using Algebra.adjoin_induction with
  | mem Y hy =>
    have hA : Y ∈ rootAlgebra D := Algebra.subset_adjoin hy
    have hl : Y ∈ lieSpace (neutral B) := by
      obtain ⟨a,u,_,hu,rfl⟩ := hy
      exact hu.elim rootLie rootLie
    have e := LinearMap.mem_ker.mp (hk.commutator hz hl)
    have hm : (X-R X)*Y - Y*(X-R X) ∈ rootAlgebra D := by
      have ht := (stable_root_algebra D).commutator hA hx
      have hr : R X * Y - Y * R X ∈ rootAlgebra D :=
        (rootAlgebra D).sub_mem ((rootAlgebra D).mul_mem (hR X) hA) ((rootAlgebra D).mul_mem hA (hR X))
      have eq : (X-R X)*Y - Y*(X-R X) = -(Y*X-X*Y) - (R X * Y - Y * R X) := by
        rw [Matrix.sub_mul,Matrix.mul_sub];abel
      rw [eq]
      exact (rootAlgebra D).sub_mem ((rootAlgebra D).neg_mem ht) hr
    rw [hf _ hm] at e
    exact sub_eq_zero.mp e
  | algebraMap c => exact (Algebra.commutes c _).symm
  | add _ _ _ _ h k => exact h.add_right k
  | mul _ _ _ _ h k => exact h.mul_right k

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def RootBounds : Prop :=
  ∀ i : SimpleIndex D, CompactOrbit (mixed C) (velocity (C.pin i.val)) ∧
    CompactOrbit (mixed C) (velocity ((lines C).v i))

theorem opposite_twice (i : SimpleIndex D) :
    twice (velocity ((lines C).v i)) (velocity (C.pin i.val)) =
      (2 : ℂ) • velocity ((lines C).v i) := by
  let E := velocity (C.pin i.val)
  let Y := velocity ((lines C).v i)
  have h : (E*Y-Y*E)*Y = Y*(E*Y-Y*E) - (2 : ℂ) • Y := (lines_normalized C i).2
  change (Y*E-E*Y)*Y - Y*(Y*E-E*Y) = (2 : ℂ) • Y
  rw [← neg_sub (E*Y),Matrix.neg_mul,Matrix.mul_neg,h]
  abel

theorem root_orbits (h : RootBounds C) : rootAlgebra D ≤ orbitAlgebra (mixed C) := by
  apply Algebra.adjoin_le
  rintro _ ⟨a,u,ha,hu,rfl⟩
  let i : SimpleIndex D := ⟨a,ha⟩
  have hp := pinned_positive (C := C) i
  have hn := (lines C).root i
  rcases hu with hu|hu
  · have aux {x : ℂ → GLPoints m ℂ} (hx : RootMap D.target (neutral B) a x) :
        RootMap D.target (neutral B) (- -i.val) x := by rw [neg_neg];exact hx
    obtain ⟨c,hc⟩ := scale_unique_velocity community_criterion hn (aux hp) (aux hu)
      ⟨2,by norm_num,opposite_twice C i⟩
    rw [hc]
    exact (orbitAlgebra (mixed C)).smul_mem (h i).1 _
  obtain ⟨c,hc⟩ := scale_unique_velocity community_criterion hp hn hu
    ⟨2,by norm_num,fixed_twice C i⟩
  rw [hc]
  exact (orbitAlgebra (mixed C)).smul_mem (h i).2 _

theorem adjoint_of_root (h : RootBounds C) : BoundedAdjoint C := by
  intro X hx
  obtain ⟨A,hA,he⟩ := central_part D X hx
  have hc : X-A ∈ orbitAlgebra (mixed C) :=
    compact_comm (fun g hg => he _ (mixed_algebra C hg).1)
  change X ∈ orbitAlgebra (mixed C)
  simpa using (orbitAlgebra (mixed C)).add_mem hc (root_orbits C h hA)

theorem root_polar {v : Ramanujan.Place F} (h : RootBounds C) (q : PlaceLift v) :
    LeviPolar C q :=
  rotation_polar C (bounded_of_adjoint C (adjoint_of_root C h)) q

end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def pos (i : SimpleIndex D) := velocity (C.pin i.val)
def neg (i : SimpleIndex D) := velocity ((lines C).v i)
def br (X Y : Square m) := X*Y-Y*X
def cor (i : SimpleIndex D) := br (pos C i) (neg C i)

theorem stable : StableDirections B (lieSpace (neutral B)) :=
  fun g hg => normal_lie _ g (fun _ hx => (neutral B).mul_mem ((neutral B).mul_mem hg hx)
    ((neutral B).inv_mem hg))

theorem pos_lie (i : SimpleIndex D) : pos C i ∈ lieSpace (neutral B) :=
  rootLie (pinned_positive (C := C) i)

theorem neg_lie (i : SimpleIndex D) : neg C i ∈ lieSpace (neutral B) :=
  rootLie ((lines C).root i)

theorem cor_lie (i : SimpleIndex D) : cor C i ∈ lieSpace (neutral B) :=
  stable.commutator (pos_lie C i) (neg_lie C i)

theorem cor_fixed (i : SimpleIndex D) (t : SplitPoints r ℂ) :
    actMatrix (D.target.t t) (cor C i) = cor C i :=
  root_bracket_fixed (pinned_positive (C := C) i) ((lines C).root i) t

theorem cor_torus (i : SimpleIndex D) :
    ∃ t : ℂ → SplitPoints r ℂ, ∀ z, D.target.t (t z) = expMatrix (cor C i) z := by
  obtain ⟨t,ht,_⟩ := torus_lift D.target (cor_lie C i) (cor_fixed C i)
  exact ⟨t,ht⟩

theorem comm_cor (i : SimpleIndex D) (X : Square m)
    (hx : ∀ t, X * (D.target.t t).val = (D.target.t t).val * X) :
    X * cor C i = cor C i * X := by
  obtain ⟨t,ht⟩ := cor_torus C i
  have he (z : ℂ) : X * (expMatrix (cor C i) z).val = (expMatrix (cor C i) z).val * X := by
    rw [← ht,hx]
  have h := (expMatrix_deriv (cor C i)).const_mul X
  simp only [he] at h
  exact h.unique ((expMatrix_deriv _).mul_const X)

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def adj (H X Y : Square m) : Prop := Xᴴ * H = H * Y

theorem adj.swap {H X Y : Square m} (h : adj H X Y) (hp : H.PosDef) : adj H Y X := by
  have he := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    hp.isHermitian.eq] at he
  exact he.symm

theorem adj.product {H X Y A B : Square m} (hx : adj H X Y) (ha : adj H A B) :
    adj H (X*A) (B*Y) := by
  unfold adj at *
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,hx,← Matrix.mul_assoc,ha,Matrix.mul_assoc]

theorem adj.bracket {H X Y A B : Square m} (hx : adj H X Y) (ha : adj H A B) :
    adj H (br X A) (br B Y) := by
  unfold adj br
  rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,hx.product ha,ha.product hx]

def Phased (D : BasedDual G B r) (H : Square m) := ∀ t, Phase t → D.target.t t ∈ isometries H

theorem rank_metric (i : SimpleIndex D) :
    ∃ H : Square m, (H.PosDef ∧ adj H (pos C i) (neg C i)) ∧ Phased D H := by
  refine phase_fixed D.target (fun H => H.PosDef ∧ adj H (pos C i) (neg C i)) (individual C i) ?_
  intro H t hh ht
  refine ⟨pos_add H hh.1 (D.target.t t),?_⟩
  have e := phase_moved C (pinned_positive (C := C) i) ((lines C).root i) t ht 1 H
  have f : outer C 1 = 1 := by simp [outer]
  simp only [f,move,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one] at e
  unfold adj pos neg
  rw [Matrix.mul_add,Matrix.add_mul,e hh.2]
  exact congrArg (· + _) hh.2

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem torus_transfer (i : SimpleIndex D) (H : Square m) (h : Phased D H) :
    adj H (cor C i) (cor C i) := by
  obtain ⟨A,⟨hp,he⟩,ha⟩ := rank_metric C i
  have hc : adj A (cor C i) (cor C i) := he.bracket (he.swap hp)
  obtain ⟨P,hP⟩ := hp.isUnit
  let X := (P⁻¹).val * H
  have e : A * X = H := by rw [← hP];exact Units.mul_inv_cancel_left _ _
  have k (t : SplitPoints r ℂ) :
      X * (D.target.t t).val = (D.target.t t).val * X := by
    have ht : barT (barT t) = t := by ext;simp [barT]
    have a := torus_hermitian A ha (barT t)
    have b := torus_hermitian H h (barT t)
    rw [ht] at a b
    apply hp.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,e,← b,← Matrix.mul_assoc,← a,Matrix.mul_assoc,e]
  unfold adj at hc ⊢
  rw [← e,← Matrix.mul_assoc,hc,Matrix.mul_assoc,Matrix.mul_assoc A X,comm_cor C i X k]

theorem common_cartan (D : BasedDual G B r) : ∃ H : Square m, H.PosDef ∧ Phased D H := by
  refine phase_fixed D.target Matrix.PosDef ⟨1,Matrix.PosDef.one⟩ ?_
  exact fun H t hp _ => pos_add H hp (D.target.t t)

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

open AmbientModels

theorem trace_move (P : GLPoints m ℂ) (X Y : Square m) :
    (coordChange P X * coordChange P Y).trace = (X * Y).trace := by
  rw [← map_mul]
  change (P.val * (X*Y) * (P⁻¹).val).trace = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]

theorem adj.trace_pos {H X Y : Square m} (h : adj H X Y) (hp : H.PosDef)
    (hx : X ≠ 0) : 0 < (X * Y).trace := by
  obtain ⟨P,he⟩ := gram_basis hp
  rw [← trace_move P,change_pair _ _ _ _ he.symm h]
  refine lt_of_le_of_ne (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg ?_
  intro e
  apply hx
  apply (coordChange P).injective
  rw [map_zero]
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp e.symm

theorem trace_reality {H X Y : Square m} (h : adj H X X) (k : adj H Y Y)
    (hp : H.PosDef) : star (X * Y).trace = (X * Y).trace := by
  obtain ⟨P,he⟩ := gram_basis hp
  rw [← trace_move P,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
    ← change_pair _ _ _ _ he.symm h,← change_pair _ _ _ _ he.symm k,Matrix.trace_mul_comm]

theorem trace_br (X Y Z : Square m) :
    (br X Y * Z).trace = (X * br Y Z).trace := by
  unfold br
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_sub,Matrix.mul_assoc,
    Matrix.trace_mul_comm (Y*X),← Matrix.mul_assoc Z,Matrix.trace_mul_comm (Z*Y)]

theorem pos_trace (i : SimpleIndex D) : 0 < (pos C i * neg C i).trace := by
  obtain ⟨H,⟨hp,ha⟩,_⟩ := rank_metric C i
  exact ha.trace_pos hp (velocity_nonzero (pinned_positive (C := C) i))

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm
