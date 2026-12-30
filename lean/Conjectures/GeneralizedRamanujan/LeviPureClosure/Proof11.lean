import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof10

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix.SpecialLinearGroup
theorem big_cell (s : SL) (h : s.val 1 0 ≠ 0) :
    ∃ x y z : ℂ, s = upper x * lower y * upper z := by
  have hd := s.property
  rw [Matrix.det_fin_two] at hd
  refine ⟨(s.val 0 0 - 1) / s.val 1 0, s.val 1 0, (s.val 1 1 - 1) / s.val 1 0,?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply] <;>
    field_simp <;> ring_nf
  linear_combination -hd

theorem short_word (s : SL) :
    ∃ a x y z : ℂ, s = lower a * (upper x * lower y * upper z) := by
  by_cases h : s.val 1 0 = 0
  · have hd := s.property
    rw [Matrix.det_fin_two,h,mul_zero,sub_zero] at hd
    have ha : s.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
    have e : (lower 1 * s).val 1 0 ≠ 0 := by
      simp [lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply,h,ha]
    obtain ⟨x,y,z,hz⟩ := big_cell _ e
    exact ⟨-1,x,y,z,by rw [← hz,← mul_assoc,← lowerSum,neg_add_cancel,lowerZero,one_mul]⟩
  obtain ⟨x,y,z,hz⟩ := big_cell s h
  exact ⟨0,x,y,z,by rw [lowerZero,one_mul,hz]⟩

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def reflected (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  (ℂ ∙ ev m reflectRoot) * lowPowers m * (ℂ ∙ ev m reflectRoot⁻¹)

theorem lower_mem (m : ℕ) (t : ℂ) : ev m (lower t) ∈ reflected m := by
  rw [flipConjugate,map_mul,map_mul]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) (upper_mem _ _)) (Submodule.mem_span_singleton_self _)

def wide (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  reflected m * (lowPowers m * reflected m * lowPowers m)

theorem ev_mem (m : ℕ) (s : SL) : ev m s ∈ wide m := by
  obtain ⟨a,x,y,z,rfl⟩ := short_word s
  simp only [map_mul]
  exact Submodule.mul_mem_mul (lower_mem _ _) (Submodule.mul_mem_mul
    (Submodule.mul_mem_mul (upper_mem _ _) (lower_mem _ _)) (upper_mem _ _))

instance wideFinite (m : ℕ) : FiniteDimensional ℂ (wide m) := by
  have hu : (lowPowers m).FG := Submodule.fg_span (Set.finite_range _)
  have hl : (reflected m).FG :=
    ((Submodule.fg_span_singleton _).mul hu).mul (Submodule.fg_span_singleton _)
  exact (Submodule.fg_iff_finiteDimensional _).mp (hl.mul ((hu.mul hl).mul hu))

def coordEv (m : ℕ) (s : SL) : wide m := ⟨ev m s,ev_mem m s⟩

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def readAt (k : Kind m) (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)) : Dual ℂ (wide m) where
  toFun x := l ((x.val k) v)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem read_span (m : ℕ) :
    Submodule.span ℂ (Set.range (fun t : Kind m × (Fin m → ℂ) × Dual ℂ (Fin m → ℂ) =>
      readAt t.1 t.2.1 t.2.2)) = ⊤ := by
  refine Reynolds.span_dual (V := ↥(wide m)) (fun t : Kind m × (Fin m → ℂ) × Dual ℂ (Fin m → ℂ) => readAt t.1 t.2.1 t.2.2) ?_
  intro x h
  apply Subtype.ext
  funext k
  apply LinearMap.ext
  intro v
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l => h (k,v,l)

theorem dual_regular (l : Dual ℂ (wide m)) : ∃ p : Poly, ∀ s,
    l (coordEv m s) = MvPolynomial.eval (entries s) p := by
  have hl := (show l ∈ (⊤ : Submodule ℂ (Dual ℂ (wide m))) from Submodule.mem_top)
  rw [← read_span] at hl
  induction hl using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,v,r⟩,rfl⟩ := hf
    exact k.regular v r
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ h g =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := g
    exact ⟨p+q,fun s => by rw [LinearMap.add_apply,hp,hq,map_add]⟩
  | smul a x _ h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨MvPolynomial.C a * p,fun s => by simp [hp]⟩

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Reynolds Matrix.SpecialLinearGroup
theorem dual_axis (l : Dual ℂ (wide m)) :
    (fun t : SplitPoints 1 ℂ => l (coordEv m (diagonal (t 0)))) ∈ weightSpan ℂ 1 := by
  obtain ⟨p,hp⟩ := dual_regular l
  simp_rw [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval_C]
    have e : (fun _ : SplitPoints 1 ℂ => z) = z • (1 : SplitPoints 1 ℂ → ℂ) := by ext; simp
    rw [e]
    exact Submodule.smul_mem _ z weightSpan.one
  | add p q hp hq =>
    simp only [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p a hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact weightSpan.mul hp (axis_entry a)

def circleSpan (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  Submodule.span ℂ (ev m '' compactRank)

theorem diag_lattice (n : ℤ) : diagonal (Reynolds.rotation ^ n) ∈ compactRank := by
  let z := (Circle.exp 1) ^ n
  have ez : Reynolds.rotation ^ n = Circle.toUnits z := (map_zpow Circle.toUnits _ _).symm
  rw [ez]
  suffices ∀ a : ℂˣ, star (a : ℂ) = (a : ℂ)⁻¹ → diagonal a ∈ compactRank by
    apply this
    change star (z : ℂ) = (z : ℂ)⁻¹
    simp [← Circle.coe_inv_eq_conj]
  intro a ha
  change (starRingEnd ℂ) (a : ℂ) = _ at ha
  change (diag2 (a : ℂ) a.ne_zero).val.conjTranspose * (diag2 (a : ℂ) a.ne_zero).val = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe,Matrix.mul_apply,Fin.sum_univ_two,ha]

theorem diag_span (m : ℕ) (z : ℂˣ) : ev m (diagonal z) ∈ circleSpan m := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := circleSpan m),Submodule.mem_dualCoannihilator]
  intro l hl
  have h := dual_axis (l.comp (wide m).subtype)
  have e := lattice_dense Reynolds.rotation rotation_injective h (fun s =>
    (Submodule.mem_dualAnnihilator l).mp hl _
      (Submodule.subset_span ⟨_,diag_lattice (s.toAdd 0),rfl⟩))
  exact congrFun e (fun _ => z)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def leftRot : SL := ⟨!![3/5,4/5;-(4/5),3/5],by norm_num [Matrix.det_fin_two]⟩
def rightRot : SL := ⟨!![4/5,-(3/5);3/5,4/5],by norm_num [Matrix.det_fin_two]⟩
def gain : ℂˣ := Units.mk0 (3/4) (by norm_num)

theorem left_ok : leftRot ∈ compactRank := by
  change leftRot.val.conjTranspose * leftRot.val = 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [leftRot,map_ofNat,Matrix.mul_apply,Fin.sum_univ_two]

theorem right_ok : rightRot ∈ compactRank := by
  change rightRot.val.conjTranspose * rightRot.val = 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rightRot,map_ofNat,Matrix.mul_apply,Fin.sum_univ_two]

open Matrix.SpecialLinearGroup in
theorem boost : leftRot * diagonal gain * rightRot = upper (7/12) := by
  have e : diagonal gain = diag2 (gain : ℂ) gain.ne_zero := rfl
  rw [e]
  apply Subtype.ext
  rw [coe_mul,coe_mul,diag2_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [leftRot,rightRot,gain,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two,
      upper,transvection_coe,Matrix.single_apply]

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

theorem circle_mem (m : ℕ) {s : SL} (h : s ∈ compactRank) : ev m s ∈ circleSpan m :=
  Submodule.subset_span ⟨s,h,rfl⟩

theorem circle_mul {s t : SL} (hs : ev m s ∈ circleSpan m) (ht : ev m t ∈ circleSpan m) :
    ev m (s*t) ∈ circleSpan m := by
  have e : circleSpan m * circleSpan m ≤ circleSpan m := by
    unfold circleSpan
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    refine ⟨u*v,?_,map_mul _ _ _⟩
    unfold compactRank at *
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc u.val.conjTranspose,hu,Matrix.one_mul,hv]
  rw [map_mul]
  exact e (Submodule.mul_mem_mul hs ht)

theorem upper_circle (m : ℕ) (t : ℂ) : ev m (upper t) ∈ circleSpan m := by
  by_cases h : t = 0
  · rw [h,upperZero]
    exact circle_mem m (by change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * 1 = 1;simp)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t / (7/12)) (by decide : 0 < 2)
  have hn : z ≠ 0 := fun e => h (by rw [e,zero_pow (by decide : 2 ≠ 0)] at hz;exact
    (div_eq_zero_iff.mp hz.symm).resolve_right (by norm_num))
  let a := Units.mk0 z hn
  have he : diagonal a * upper (7/12) * (diagonal a)⁻¹ = upper t := by
    rw [diagUpper]
    change upper (z^2 * _) = _
    rw [hz,div_mul_cancel₀ _ (by norm_num : (7/12 : ℂ) ≠ 0)]
  rw [← he,← map_inv,← boost]
  exact circle_mul (circle_mul (diag_span _ _) (circle_mul (circle_mul
    (circle_mem _ left_ok) (diag_span _ _)) (circle_mem _ right_ok))) (diag_span _ _)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix.SpecialLinearGroup
theorem reflect_pair :
    (upper 1 * lower (-1) * upper 1) ∈ compactRank ∧
    (upper (-1) * lower 1 * upper (-1)) ∈ compactRank := by
  constructor <;> unfold compactRank <;> simp only [Set.mem_ofPred_eq,coe_mul] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]

theorem lower_circle (m : ℕ) (t : ℂ) : ev m (lower t) ∈ circleSpan m := by
  rw [flipRoot]
  exact circle_mul (circle_mul (circle_mem _ reflect_pair.1) (upper_circle _ _))
    (circle_mem _ reflect_pair.2)

theorem full_circle (m : ℕ) (s : SL) : ev m s ∈ circleSpan m := by
  obtain ⟨a,x,y,z,rfl⟩ := short_word s
  exact circle_mul (lower_circle _ _) (circle_mul (circle_mul (upper_circle _ _)
    (lower_circle _ _)) (upper_circle _ _))

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def good (m : ℕ) (R : ℝ) : Set (Kind m) :=
  {k | ∀ s ∈ compactRank, ‖(GLop m (k.f s)).val‖ ≤ R}

theorem circle_bound (R : ℝ) (x : Kind m → (End ℂ (Fin m → ℂ))) (h : x ∈ circleSpan m) :
    ∃ C : ℝ, ∀ k ∈ good m R, ‖op m (x k)‖ ≤ C := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,hs,rfl⟩ := hf
    exact ⟨R,fun k hk => hk s hs⟩
  | zero => exact ⟨0,fun _ _ => by change ‖LinearMap.toContinuousLinearMap (0 : (End ℂ (Fin m → ℂ)))‖ ≤ _;simp⟩
  | add f g _ _ h g' =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g'
    refine ⟨a+b,fun k hk => ?_⟩
    change ‖op m (f k) + op m (g k)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (ha k hk) (hb k hk))
  | smul c f _ h =>
    obtain ⟨a,ha⟩ := h
    refine ⟨‖c‖ * a,fun k hk => ?_⟩
    change ‖c • op m (f k)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (ha k hk) (norm_nonneg _)

theorem point_bound (m : ℕ) (R : ℝ) (s : SL) :
    ∃ C : ℝ, ∀ k ∈ good m R, k.f s ∈ ball m C := by
  obtain ⟨a,ha⟩ := circle_bound R _ (full_circle m s)
  obtain ⟨b,hb⟩ := circle_bound R _ (full_circle m s⁻¹)
  refine ⟨max a b, fun k hk => ⟨(ha k hk).trans (le_max_left _ _),?_⟩⟩
  change ‖((GLop m (k.f s))⁻¹).val‖ ≤ _
  rw [← map_inv,← map_inv]
  exact (hb k hk).trans (le_max_right _ _)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def nilValue (m : ℕ) : wide m :=
  ⟨fun k => k.N,by
    have hl : (1 : Kind m → (End ℂ (Fin m → ℂ))) ∈ reflected m := by
      simpa only [lowerZero,map_one] using lower_mem m 0
    have hu : (1 : Kind m → (End ℂ (Fin m → ℂ))) ∈ lowPowers m := by
      simpa only [upperZero,map_one] using upper_mem m 0
    have hn : (fun k : Kind m => k.N) ∈ lowPowers m :=
      Submodule.subset_span ⟨⟨1,by omega⟩,by funext;exact pow_one _⟩
    simpa only [wide,one_mul,mul_one] using Submodule.mul_mem_mul hl
      (Submodule.mul_mem_mul (Submodule.mul_mem_mul hn hl) hu)⟩

theorem dual_deriv (l : Dual ℂ (wide m)) :
    HasDerivAt (fun t => l (coordEv m (upper t))) (l (nilValue m)) 0 := by
  have hl := (show l ∈ (⊤ : Submodule ℂ (Dual ℂ (wide m))) from Submodule.mem_top)
  rw [← read_span] at hl
  induction hl using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨k,v,r⟩,rfl⟩ := hf
    let L : Dual ℂ (End ℂ (Fin m → ℂ)) := r.comp (LinearMap.applyₗ (R := ℂ) v)
    change HasDerivAt (fun t => L (k.f (upper t)).val) (L k.N) 0
    simp_rw [fixed_exp]
    exact truncVelocity _ _ (degree_nil k) L
  | zero => simpa using hasDerivAt_const (𝕜 := ℂ) 0 (0 : ℂ)
  | add x y _ _ h g => exact h.fun_add g
  | smul c x _ h => exact h.const_mul c

theorem nil_span (m : ℕ) : (fun k : Kind m => k.N) ∈ circleSpan m := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := circleSpan m),Submodule.mem_dualCoannihilator]
  intro l hl
  have d := dual_deriv (l.comp (wide m).subtype)
  have e : (fun t => (l.comp (wide m).subtype) (coordEv m (upper t))) = fun _ => 0 :=
    funext fun t => (Submodule.mem_dualAnnihilator l).mp hl _ (full_circle m (upper t))
  rw [e] at d
  exact d.unique (hasDerivAt_const (𝕜 := ℂ) 0 (0 : ℂ))

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2
open ModelSpace

abbrev Pack (m : ℕ) := (SL → (End ℂ (Fin m → ℂ))ˣ) × ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
def data (k : Kind m) : Pack m := (k.f,op m k.N)
def packed (B : DualFrame W (Fin m → ℂ)) (R : ℝ) : Set (Pack m) :=
  closure (data '' {k : Kind m | k ∈ good m R ∧ ∀ s, k.f s ∈ B.J})

theorem pack_compact (B : DualFrame W (Fin m → ℂ)) (R : ℝ) : IsCompact (packed B R) := by
  choose C hC using point_bound m R
  obtain ⟨a,ha⟩ := circle_bound R _ (nil_span m)
  have h := (isCompact_univ_pi (fun s => compact_ball m (C s))).prod
    (isCompact_closedBall (0 : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) a)
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨k,⟨hk,_⟩,rfl⟩
  refine ⟨fun s _ => hC s k hk,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ha k hk

variable {R : ℝ} (x : packed B R)
theorem extend_closed {Y : Type} [TopologicalSpace Y] {f : Pack m → Y}
    {S : Set Y} (hs : IsClosed S) (hf : Continuous f)
    (h : ∀ k ∈ good m R, (∀ s, k.f s ∈ B.J) → f (data k) ∈ S) :
    f x.val ∈ S := by
  refine closure_minimal ?_ (hs.preimage hf) x.property
  rintro _ ⟨k,⟨hk,hi⟩,rfl⟩
  exact h k hk hi

theorem extend_eq {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : Pack m → Y}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k : Kind m, f (data k) = g (data k)) : f x.val = g x.val :=
  extend_closed x (isClosed_eq hf hg) continuous_id (fun k _ _ => h k)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2
open ModelSpace
variable {R : ℝ} (x : packed B R)

theorem eval_cont (m : ℕ) (s : SL) : Continuous (fun a : Pack m => a.1 s) :=
  (continuous_apply s).comp continuous_fst

theorem in_group (s : SL) : x.val.1 s ∈ B.J :=
  extend_closed x (closed_neutral analytic_coeff B) (eval_cont m s) (fun _ _ hi => hi s)

def intoGroup : SL →* B.G where
  toFun s := ⟨x.val.1 s,B.sub (in_group x s)⟩
  map_one' := Subtype.ext (extend_eq x (eval_cont m 1) (continuous_const (y := (1 : (End ℂ (Fin m → ℂ))ˣ)))
    (fun k => k.f.map_one))
  map_mul' s t := Subtype.ext (extend_eq x (eval_cont m (s*t))
    ((eval_cont m s).mul (eval_cont m t)) (fun k => k.f.map_mul s t))

def sampleMap (m : ℕ) : Dual ℂ (wide m) →ₗ[ℂ] (SL → ℂ) where
  toFun l s := l (coordEv m s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual_fin (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :
    FiniteDimensional ℂ (Dual ℂ E) := by infer_instance

theorem pack_regular (v : (Fin m → ℂ)) (l : Dual ℂ (Fin m → ℂ)) : ∃ p : Poly, ∀ s,
    l ((x.val.1 s).val v) = MvPolynomial.eval (entries s) p := by
  let f := fun a : Pack m => fun s => l ((a.1 s).val v)
  have hf : Continuous f := continuous_pi fun s =>
    (analytic_coeff (l.comp (LinearMap.applyₗ (R := ℂ) v))).comp (eval_cont m s)
  let _ : FiniteDimensional ℂ (wide m) := wideFinite m
  let _ : FiniteDimensional ℂ (Dual ℂ (wide m)) := dual_fin ↥(wide m)
  let _ := LinearMap.finiteDimensional_range (sampleMap m)
  have hs := (sampleMap m).range.isClosed_of_finiteDimensional
  obtain ⟨r,hr⟩ := extend_closed x hs hf (fun k _ _ => ⟨readAt k v l,rfl⟩)
  obtain ⟨p,hp⟩ := dual_regular r
  exact ⟨p,fun s => (congrFun hr s).symm.trans (hp s)⟩

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2
open ModelSpace
variable {R : ℝ} (x : packed B R)

theorem op_exp (n : ℕ) (N : (End ℂ (Fin m → ℂ))) (t : ℂ) :
    op m (truncated n N t) = ∑ i ∈ Finset.range n, (t^i / (i.factorial : ℂ)) • (op m N)^i := by
  simp_rw [← map_pow]
  change LinearMap.toContinuousLinearMap (truncated n N t) = _
  rw [truncated,map_sum]
  simp only [map_smul]
  rfl

theorem op_inj (m : ℕ) : Function.Injective (op m) :=
  LinearMap.toContinuousLinearMap.injective

theorem pack_nil : x.val.2.toLinearMap ^ (m+2) = 0 := by
  have e : x.val.2 ^ (m+2) = 0 := by
    refine extend_eq x (continuous_snd.pow (m+2)) continuous_const ?_
    intro k
    change (op m k.N) ^ (m+2) = 0
    rw [← map_pow,degree_nil]
    rfl
  apply op_inj m
  rw [map_pow]
  exact e

theorem pack_exp (t : ℂ) :
    (x.val.1 (upper t)).val = truncated (m+2) x.val.2.toLinearMap t := by
  apply op_inj m
  rw [op_exp]
  have hc : Continuous (fun p : Pack m => op m (p.1 (upper t)).val) :=
    Units.continuous_val.comp ((embedding m).continuous.comp (eval_cont m (upper t)))
  have hd : Continuous (fun p : Pack m =>
      ∑ i ∈ Finset.range (m+2), (t^i / (i.factorial : ℂ)) • p.2^i) :=
    continuous_finsetSum _ fun i _ => (continuous_const (y := (t^i / (i.factorial : ℂ)))).smul (continuous_snd.pow i)
  refine extend_eq x hc hd ?_
  intro k
  change op m (k.f (upper t)).val = _
  rw [fixed_exp,op_exp]
  rfl

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2
open ModelSpace
variable {R : ℝ} (x : packed B R)

theorem pack_tangent : Tangent B.J x.val.2.toLinearMap := by
  apply UniCurve.velocity_tangent (fun t => x.val.1 (upper t)) (fun t => in_group x _)
  · rw [pack_exp,truncated_zero_time _ (by omega)]
  simp_rw [pack_exp]
  exact truncVelocity _ _ (pack_nil x)

def pack_family (B : DualFrame W (Fin m → ℂ)) (R : ℝ) :
    Family {u : B.G | u.val ∈ ball m R} (fun y : packed B R => intoGroup y) where
  compact := compact_cut B R
  cont s := ((eval_cont m s).comp continuous_subtype_val).subtype_mk _
  fibers := closed_fiber analytic_coeff B
  coeff l := (analytic_coeff l).comp continuous_subtype_val
  N y := y.val.2.toLinearMap
  tangent := pack_tangent
  exp y := ⟨m+2,by omega,pack_nil y,pack_exp y⟩
  inside := in_group
  alg := pack_regular

theorem packed_models (h : UniformBound D B) : SimultaneousModels D B := by
  obtain ⟨c,hc⟩ := h
  refine ⟨inferInstance,inferInstance,inferInstance,packed B c,inferInstance,
    isCompact_iff_compactSpace.mp (pack_compact B c),_,_,pack_family B c,?_⟩
  intro Q φ he hb
  obtain ⟨g,hg,hw,hs⟩ := hc Q φ he hb
  let k := shifted (baseKind Q φ he) g.val
  have hi : ∀ s, k.f s ∈ B.J := fun s =>
    B.J.mul_mem (B.J.mul_mem hg (he.2.1 s)) (B.J.inv_mem hg)
  have hx : data k ∈ packed B c := subset_closure ⟨k,⟨hs,hi⟩,rfl⟩
  exact ⟨g,⟨data k,hx⟩,hg,in_ball c φ g hw,fun s => Subtype.ext rfl⟩

end AmbientModels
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
theorem models_of_uniform (h : LeviBound C p) : LeviModels C p :=
  fun S L => packed_models (h S L)

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def compactSL : Subgroup SL where
  carrier := compactRank
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * 1 = 1;simp
  mul_mem' := by
    intro u v hu hv
    unfold compactRank at *
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc u.val.conjTranspose,hu,Matrix.one_mul,hv]
  inv_mem' := by
    intro u hu
    change u.val.conjTranspose * u.val = 1 at hu
    have e : u.val * (u⁻¹).val = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel];rfl
    have f : u.val.conjTranspose = (u⁻¹).val := left_inv_eq_right_inv hu e
    change (u⁻¹).val.conjTranspose * (u⁻¹).val = 1
    rw [← f,Matrix.conjTranspose_conjTranspose,f,e]

theorem su_bound (u : compactSL) (i j : Fin 2) : ‖u.val.val i j‖ ≤ 1 := by
  have h : u.val.val.conjTranspose * u.val.val = 1 := u.property
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M j j).re) h
  simp [Matrix.mul_apply,Fin.sum_univ_two,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,-Complex.ofReal_pow] at e
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg ‖u.val.val 0 j‖,sq_nonneg ‖u.val.val 1 j‖]

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

def boundedFns (ι : Type) : Subalgebra ℂ (ι → ℂ) :=
  { carrier := {f | ∃ c : ℝ, ∀ n, ‖f n‖ ≤ c}, add_mem' := by
      rintro f g ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,fun n => (norm_add_le (f n) (g n)).trans (add_le_add (ha n) (hb n))⟩
    algebraMap_mem' z := ⟨‖z‖,fun _ => le_rfl⟩
    mul_mem' := by
      rintro f g ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a*b,fun n => ?_⟩
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul (ha n) (hb n) (norm_nonneg _) ((norm_nonneg _).trans (ha n)) }

theorem op_bound {ι : Type} (f : ι → (End ℂ (Fin m → ℂ)))
    (h : PureComparison.controlled (boundedFns ι) f) :
    ∃ C : ℝ, ∀ i, ‖op m (f i)‖ ≤ C := by
  have hv (v : (Fin m → ℂ)) : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ‖f i v‖ ≤ R := by
    have he (j : Fin m) : ∃ c : ℝ, ∀ i, ‖f i v j‖ ≤ c := h v (LinearMap.proj j)
    choose c hc using he
    obtain ⟨R,hR⟩ := (Set.finite_range c).bddAbove
    refine ⟨max R 0,le_max_right _ _,fun i => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr ?_⟩
    exact fun j => (hc j i).trans ((hR (Set.mem_range_self j)).trans (le_max_left _ _))
  let b := Pi.basisFun ℂ (Fin m)
  choose c hc he using fun j => hv (b j)
  refine ⟨∑ j, c j,fun i => (op m (f i)).opNorm_le_bound (Finset.sum_nonneg fun j _ => hc j) ?_⟩
  intro x
  change ‖f i x‖ ≤ _
  conv => lhs;rw [← b.sum_repr x]
  rw [map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [map_smul,norm_smul,mul_comm (c j)]
  exact mul_le_mul (norm_le_pi_norm x j) (he j i) (norm_nonneg _) (norm_nonneg _)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

open PureComparison
variable (φ : W × SL →* B.G) {Q : LocalWD D B}

def jointRep : W × compactSL →* B.G :=
  φ.comp ((MonoidHom.id W).prodMap compactSL.subtype)

theorem joint_bound (he : Completes Q φ) (hb : BoundedWeil (B := B) φ) :
    ∃ R : ℝ, ∀ i, ‖(GLop m (jointRep φ i).val).val‖ ≤ R := by
  let S := boundedFns (W × compactSL)
  have h₁ : controlled S (fun i => wdValue φ (i.1,1)) := by
    intro v l
    obtain ⟨c,hc⟩ := hb v l
    exact ⟨c,fun i => hc i.1⟩
  have h₂ := controlled_sl S he (fun i => i.2.val)
    (fun a => ⟨1,fun i => su_bound i.2 a.1 a.2⟩)
  obtain ⟨c,hc⟩ := op_bound _ (controlled_mul S h₁ h₂)
  refine ⟨c,fun i => ?_⟩
  have e := hc i
  rw [← map_mul] at e
  simpa only [Prod.mk_mul_mk,mul_one,one_mul] using! e

def jointGroup : Subgroup B.G := (jointRep φ).range.topologicalClosure

theorem compact_joint (he : Completes Q φ) (hb : BoundedWeil (B := B) φ) :
    IsCompact (jointGroup φ : Set B.G) := by
  obtain ⟨c,hc⟩ := joint_bound φ he hb
  have h := compact_cut B c
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨i,rfl⟩
  refine ⟨hc i,?_⟩
  change ‖((GLop m (jointRep φ i).val)⁻¹).val‖ ≤ _
  rw [← map_inv,← Subgroup.coe_inv,← map_inv]
  exact hc i⁻¹

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

section
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (E : L → ℝ) (H : Subgroup L)

def envelope (r : ℝ) : Set (L × ℝ) :=
  {z | z.2 ≤ r ∧ ∀ b : H, E (b.val * z.1) ≤ z.2}

theorem compact_envelope (hc : Continuous E) (hn : ∀ x, 0 ≤ E x)
    (hp : ∀ c, IsCompact {x | E x ≤ c}) (r : ℝ) : IsCompact (envelope E H r) := by
  apply ((hp r).prod (isCompact_Icc (a := (0 : ℝ)) (b := r))).of_isClosed_subset
  · unfold envelope
    rw [Set.ofPred_and]
    refine (isClosed_le continuous_snd continuous_const).inter (ModelSpace.closed_all ?_)
    intro b
    exact isClosed_le (hc.comp (continuous_const.mul continuous_fst)) continuous_snd
  intro z hz
  have h : E z.1 ≤ z.2 := by simpa using hz.2 1
  exact ⟨h.trans hz.1,(hn _).trans h,hz.1⟩

theorem minimax (hc : Continuous E) (hn : ∀ x, 0 ≤ E x)
    (hp : ∀ c, IsCompact {x | E x ≤ c}) (hk : IsCompact (H : Set L)) :
    ∃ (g : L) (r : ℝ), (∀ b ∈ H, E (b*g) ≤ r) ∧ ∀ x : L, ∃ b ∈ H, r ≤ E (b*x) := by
  obtain ⟨c,hu⟩ := hk.bddAbove_image hc.continuousOn
  have he : (1,c) ∈ envelope E H c :=
    ⟨le_rfl,fun b => by change E (b.val * 1) ≤ c;rw [mul_one];exact hu ⟨_,b.property,rfl⟩⟩
  obtain ⟨z,hz,hm⟩ := (compact_envelope E H hc hn hp c).exists_isMinOn
    ⟨_,he⟩ continuous_snd.continuousOn
  refine ⟨z.1,z.2,fun b hb => hz.2 ⟨b,hb⟩,fun x => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hk.exists_isMaxOn ⟨1,H.one_mem⟩
    (hc.comp (continuous_id.mul (continuous_const (y := x)))).continuousOn
  refine ⟨b,hb,?_⟩
  rcases le_total (E (b*x)) c with h|h
  · have hx : (x,E (b*x)) ∈ envelope E H c := ⟨h,fun a => hb' a.property⟩
    exact hm hx
  exact hz.1.trans h

end

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

section
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (E : L → ℝ) (H : Subgroup L)

def StrictMidpoint (C : ℝ) : Prop :=
  ∀ u : L, C < E u → ∃ p : L, ∀ x : L, 2 * E (x*p) < E x + E (x*u)

theorem small_conjugate (hc : Continuous E) (hn : ∀ x, 0 ≤ E x)
    (hp : ∀ c, IsCompact {x | E x ≤ c}) (hk : IsCompact (H : Set L))
    (C : ℝ) (hs : StrictMidpoint E C) :
    ∃ g : L, ∀ b ∈ H, E (g * b * g⁻¹) ≤ C := by
  obtain ⟨g,r,hg,hr⟩ := minimax E H hc hn hp hk
  refine ⟨g⁻¹, fun b hb => ?_⟩
  rw [inv_inv]
  by_contra! h
  obtain ⟨p,hp'⟩ := hs _ h
  obtain ⟨a,ha,e⟩ := hr (g*p)
  have ht := hp' (a*g)
  rw [mul_assoc a g p,show a*g*(g⁻¹*b*g) = a*b*g by group] at ht
  linarith only [ht,e,hg _ ha,hg _ (H.mul_mem ha hb)]

def MetricInput : Prop :=
  Continuous E ∧ (∀ x, 0 ≤ E x) ∧ (∀ c, IsCompact {x | E x ≤ c}) ∧ ∃ C, StrictMidpoint E C

def CommonTarget (L : Type) [Group L] [TopologicalSpace L] : Prop :=
  ∃ K : Set L, IsCompact K ∧ ∀ S : Subgroup L, IsCompact (S : Set L) →
    ∃ g : L, ∀ b ∈ S, g * b * g⁻¹ ∈ K

theorem common_target (h : MetricInput E) : CommonTarget L := by
  obtain ⟨hc,hn,hp,C,hs⟩ := h
  exact ⟨_,hp C,fun S hk => small_conjugate E S hc hn hp hk C hs⟩

end

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

def NeutralTarget (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ K : Set B.G, IsCompact K ∧ ∀ S : Subgroup B.G, IsCompact (S : Set B.G) →
    ∃ g : B.G, g.val ∈ B.J ∧ ∀ b ∈ S, g*b*g⁻¹ ∈ K

theorem neutral_of_common (B : DualFrame W (Fin m → ℂ)) (h : CommonTarget B.G) : NeutralTarget B := by
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let t : Set.range B.proj → B.G := fun d => d.property.choose
  have ht (d : Set.range B.proj) : B.proj (t d) = d.val := d.property.choose_spec
  obtain ⟨K,hk,h⟩ := h
  let f := fun d (x : B.G) => (t d)⁻¹*x*t d
  refine ⟨⋃ d, f d '' K,isCompact_iUnion (fun d => hk.image ?_),?_⟩
  · exact (continuous_const.mul continuous_id).mul continuous_const
  intro S hs
  obtain ⟨g,hg⟩ := h S hs
  let d : Set.range B.proj := ⟨B.proj g,g,rfl⟩
  refine ⟨(t d)⁻¹*g,?_,fun b hb => Set.mem_iUnion.mpr ⟨d,_,hg b hb,?_⟩⟩
  · rw [← B.kernel,map_mul,map_inv,ht]
    exact inv_mul_cancel _
  unfold f
  group

theorem target_bound (B : DualFrame W (Fin m → ℂ)) (h : NeutralTarget B) (D : WeilFrame W) :
    UniformBound D B := by
  obtain ⟨K,hk,h⟩ := h
  have hc : Continuous (fun g : B.G => ‖(GLop m g.val).val‖) :=
    (Units.continuous_val.comp ((embedding m).continuous.comp continuous_subtype_val)).norm
  obtain ⟨R,hR⟩ := hk.bddAbove_image hc.continuousOn
  refine ⟨R,fun Q φ he hb => ?_⟩
  obtain ⟨g,hg,hu⟩ := h _ (compact_joint φ he hb)
  refine ⟨g,hg,fun w => ?_,fun s hs => ?_⟩
  · have e : φ (w,1) ∈ jointGroup φ := subset_closure ⟨(w,1),rfl⟩
    exact hR ⟨_,hu _ e,rfl⟩
  have e : φ (1,s) ∈ jointGroup φ := subset_closure ⟨(1,⟨s,hs⟩),rfl⟩
  exact hR ⟨_,hu _ e,rfl⟩

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

def energy (X : (Matrix (Fin d) (Fin d) ℂ)) : ℝ := (trace (X * Xᴴ)).re

theorem energy_sum (X : (Matrix (Fin d) (Fin d) ℂ)) : energy X = ∑ i, ∑ j, ‖X i j‖^2 := by
  simp [energy,Matrix.trace,Matrix.mul_apply,Complex.re_sum,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem energy_nonneg (X : (Matrix (Fin d) (Fin d) ℂ)) : 0 ≤ energy X := by
  rw [energy_sum]
  positivity

theorem energy_entry (X : (Matrix (Fin d) (Fin d) ℂ)) (i j : Fin d) : ‖X i j‖^2 ≤ energy X := by
  rw [energy_sum]
  exact (Finset.single_le_sum (f := fun k => ‖X i k‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ j, ‖X k j‖^2) (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem energy_pos (X : (Matrix (Fin d) (Fin d) ℂ)) (h : X ≠ 0) : 0 < energy X := by
  by_contra! he
  apply h
  ext i j
  apply norm_eq_zero.mp
  exact le_antisymm (by nlinarith [(energy_entry X i j).trans he]) (norm_nonneg _)

theorem energy_cont (d : ℕ) : Continuous (energy (d := d)) := by
  simp_rw [funext energy_sum]
  fun_prop

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

theorem energy_compact (c : ℝ) : IsCompact {X : (Matrix (Fin d) (Fin d) ℂ) | energy X ≤ c} := by
  have h := isCompact_univ_pi fun _ : Fin d => isCompact_univ_pi fun _ : Fin d =>
    isCompact_closedBall (0 : ℂ) (|c|+1)
  apply h.of_isClosed_subset (isClosed_le (energy_cont d) continuous_const)
  intro X hx i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  have e := (energy_entry X i j).trans hx
  nlinarith [le_abs_self c]

theorem gap (X U P : (Matrix (Fin d) (Fin d) ℂ)) (hs : Pᴴ = P) (he : U * Uᴴ = P ^ 4) :
    energy (X - X*P*P) = energy X + energy (X*U) - 2 * energy (X*P) := by
  have eq : (X - X*P*P) * (X - X*P*P)ᴴ =
      X*Xᴴ + (X*U)*(X*U)ᴴ - ((X*P)*(X*P)ᴴ + (X*P)*(X*P)ᴴ) := by
    simp only [conjTranspose_sub,conjTranspose_mul,hs]
    rw [Matrix.mul_assoc X U,← Matrix.mul_assoc U Uᴴ,he]
    noncomm_ring
  unfold energy
  rw [eq,trace_sub,trace_add,trace_add,Complex.sub_re,Complex.add_re,Complex.add_re]
  ring

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

def dualRep : L →* (Matrix (Fin d) (Fin d) ℂ) where
  toFun u := (ρ u⁻¹)ᴴ
  map_one' := by simp
  map_mul' u v := by simp

def PolarStep (u p : L) : Prop := (ρ p)ᴴ = ρ p ∧ ρ u * (ρ u)ᴴ = ρ p ^ 4

theorem polar_dual {u p : L} (h : PolarStep ρ u p) : PolarStep (dualRep ρ) u p := by
  have h₁ : (ρ p⁻¹)ᴴ = ρ p⁻¹ := by
    apply left_inv_eq_right_inv (a := ρ p)
    · conv => lhs;rhs;rw [← h.1]
      rw [← conjTranspose_mul,← map_mul,mul_inv_cancel,map_one,conjTranspose_one]
    rw [← map_mul,mul_inv_cancel,map_one]
  constructor
  · change ((ρ p⁻¹)ᴴ)ᴴ = (ρ p⁻¹)ᴴ
    rw [h₁,h₁]
  change (ρ u⁻¹)ᴴ * ((ρ u⁻¹)ᴴ)ᴴ = ((ρ p⁻¹)ᴴ)^4
  rw [conjTranspose_conjTranspose,h₁]
  apply left_inv_eq_right_inv (a := ρ u * (ρ u)ᴴ)
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (ρ u⁻¹),← map_mul,inv_mul_cancel,map_one,Matrix.one_mul,
      ← conjTranspose_mul,← map_mul,mul_inv_cancel,map_one,conjTranspose_one]
  rw [h.2,← map_pow,← map_pow,← map_mul,inv_pow,mul_inv_cancel,map_one]

theorem gap_eq {u p : L} (h : PolarStep ρ u p) (x : L) :
    energy (ρ x - ρ x * ρ p * ρ p) =
    energy (ρ x) + energy (ρ (x*u)) - 2 * energy (ρ (x*p)) := by
  rw [map_mul,map_mul]
  exact gap _ _ _ h.1 h.2

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

def cost (x : L) : ℝ := energy (ρ x) + energy (dualRep ρ x)

theorem gap_zero {u p : L} (h : PolarStep ρ u p) (x : L)
    (hz : energy (ρ x - ρ x * ρ p * ρ p) = 0) :
    energy (ρ u) = energy (ρ 1) := by
  have e : ρ x = ρ x * ρ p * ρ p := sub_eq_zero.mp
    (by_contra fun hn => (energy_pos _ hn).ne' hz)
  have eq : ρ p ^ 2 = 1 := by
    have he := congrArg (fun y => ρ x⁻¹ * y) e
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul] at he
    exact (pow_two _).trans he.symm
  unfold energy
  rw [h.2,show 4 = 2*2 by rfl,pow_mul,eq,one_pow,map_one,conjTranspose_one,Matrix.one_mul]

theorem polar_midpoint (h : ∀ u, ∃ p, PolarStep ρ u p) :
    StrictMidpoint (cost ρ) (cost ρ 1) := by
  intro u hu
  obtain ⟨p,hp⟩ := h u
  have hd := polar_dual ρ hp
  refine ⟨p,fun x => ?_⟩
  unfold cost at *
  have a := gap_eq ρ hp x
  have b := gap_eq _ hd x
  have ha := energy_nonneg (ρ x - ρ x * ρ p * ρ p)
  have hb := energy_nonneg (dualRep ρ x - dualRep ρ x * dualRep ρ p * dualRep ρ p)
  by_contra! ht
  have e := gap_zero ρ hp x (by linarith only [a,b,ha,hb,ht])
  have f := gap_zero _ hd x (by linarith only [a,b,ha,hb,ht])
  exact hu.ne (congrArg₂ (· + ·) e f).symm

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

variable [TopologicalSpace L] [IsTopologicalGroup L]
def paired (u : L) := (ρ u,dualRep ρ u)

def PolarModel (L : Type) [Group L] [TopologicalSpace L] : Prop :=
  ∃ (d : ℕ) (f : L →* (Matrix (Fin d) (Fin d) ℂ)),
    Topology.IsClosedEmbedding (paired f) ∧ ∀ u, ∃ p, PolarStep f u p

omit [IsTopologicalGroup L] in
theorem polar_metric (he : Topology.IsClosedEmbedding (paired ρ))
    (hp : ∀ u, ∃ p, PolarStep ρ u p) : MetricInput (cost ρ) := by
  have hc : Continuous (cost ρ) := ((energy_cont d).comp he.continuous.fst).add
    ((energy_cont d).comp he.continuous.snd)
  refine ⟨hc,fun _ => add_nonneg (energy_nonneg _) (energy_nonneg _),?_,_,polar_midpoint ρ hp⟩
  intro c
  have hk := he.isCompact_preimage ((energy_compact (d := d) c).prod (energy_compact c))
  apply hk.of_isClosed_subset (isClosed_le hc continuous_const)
  intro x hx
  change energy (ρ x) + energy (dualRep ρ x) ≤ c at hx
  exact ⟨(le_add_of_nonneg_right (energy_nonneg _)).trans hx,
    (le_add_of_nonneg_left (energy_nonneg _)).trans hx⟩

theorem polar_target (h : PolarModel L) : CommonTarget L := by
  obtain ⟨n,f,hf,hp⟩ := h
  exact common_target _ (polar_metric f hf hp)

end AmbientModels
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
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

def LeviPolar (C : PinnedAction D) (p : PlaceLift v) : Prop :=
  ∀ (R : StandardLevi (G.group.localPoints v) r) (K : DualLeviAt C p R),
    PolarModel K.frame.G

theorem bound_of_polar (h : LeviPolar C p) : LeviBound C p :=
  fun S L => target_bound L.frame (neutral_of_common L.frame (polar_target (h S L))) p.frame

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

open scoped NNReal

def geom (a : ℝ≥0) : ℕ → ℂ := fun n => (a : ℂ)^n
def fourthChar (a : ℝ≥0) : Multiplicative ℕ →* ℂ where
  toFun n := geom a (4*n.toAdd)
  map_one' := by simp [geom]
  map_mul' x y := by simp [geom,mul_add,pow_add]

theorem fourth_injective : Function.Injective fourthChar := by
  intro a b h
  have e := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  change (a : ℂ)^(4*1 : ℕ) = (b : ℂ)^(4*1 : ℕ) at e
  have e' : (a : ℝ)^4 = (b : ℝ)^4 := by exact_mod_cast e
  apply Subtype.ext
  exact (pow_left_inj₀ a.property b.property (by decide : (4 : ℕ) ≠ 0)).mp e'

def expSpace : Submodule ℂ (ℕ → ℂ) := Submodule.span ℂ (Set.range geom)

theorem sample_four {f : ℕ → ℂ} (hf : f ∈ expSpace) (h : ∀ n : ℕ, f (4*n) = 0) :
    f = 0 := by
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have hi := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp fourthChar fourth_injective
  have e : ∑ i ∈ c.support, c i • (fourthChar i : Multiplicative ℕ → ℂ) = 0 := by
    funext n
    have a := h n.toAdd
    simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply] at a
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    exact a
  have z := linearIndependent_iff'.mp hi c.support c e
  exact Finset.sum_eq_zero fun i hi => by simp [z i hi]

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

open scoped NNReal

theorem exp_mul {f g : ℕ → ℂ} (hf : f ∈ expSpace) (hg : g ∈ expSpace) :
    f*g ∈ expSpace := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      exact Submodule.subset_span ⟨a*b,by funext n; simp [geom,mul_pow]⟩
    | zero => rw [mul_zero];exact expSpace.zero_mem
    | add _ _ _ _ h k => rw [mul_add];exact expSpace.add_mem h k
    | smul c _ _ h => rw [mul_smul_comm];exact expSpace.smul_mem c h
  | zero => rw [zero_mul];exact expSpace.zero_mem
  | add _ _ _ _ h k => rw [add_mul];exact expSpace.add_mem h k
  | smul c _ _ h => rw [smul_mul_assoc];exact expSpace.smul_mem c h

abbrev probe (d : ℕ) := MvPolynomial (Dual ℂ (Matrix (Fin d) (Fin d) ℂ)) ℂ
def readPoly (p : probe d) (X : (Matrix (Fin d) (Fin d) ℂ)) := MvPolynomial.eval (fun l => l X) p

theorem exp_poly (p : probe d) (X : ℕ → (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ l : Dual ℂ (Matrix (Fin d) (Fin d) ℂ), (fun n => l (X n)) ∈ expSpace) :
    (fun n => readPoly p (X n)) ∈ expSpace := by
  unfold readPoly
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [MvPolynomial.eval_C]
    have e : (fun _ : ℕ => z) = z • geom 1 := by funext; simp [geom]
    rw [e]
    exact expSpace.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  | add p q hp hq =>
    simp only [map_add]
    exact expSpace.add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact exp_mul hp (h i)

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

open scoped NNReal
variable (F : (Matrix (Fin d) (Fin d) ℂ) ≃⋆ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ)) (a : Fin d → ℝ≥0)
def specMat : (Matrix (Fin d) (Fin d) ℂ) := F (Matrix.diagonal fun i => (a i : ℂ))

theorem spec_power (n : ℕ) :
    specMat F a ^ n = F (Matrix.diagonal fun i => geom (a i) n) := by
  rw [specMat,← map_pow,Matrix.diagonal_pow]
  rfl

theorem spec_star : (specMat F a)ᴴ = specMat F a := by
  change star (F _) = _
  rw [← map_star,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
  unfold specMat
  congr 2

theorem spec_exp (l : Dual ℂ (Matrix (Fin d) (Fin d) ℂ)) :
    (fun n : ℕ => l (specMat F a ^ n)) ∈ expSpace := by
  let D : (Fin d → ℂ) →ₗ[ℂ] (Matrix (Fin d) (Fin d) ℂ) := Matrix.diagonalLinearMap _ _ _
  let L := l.comp (F.toAlgEquiv.toLinearMap.comp D)
  let b := Pi.basisFun ℂ (Fin d)
  have e : (fun n : ℕ => l (specMat F a ^ n)) =
      ∑ i, (L (b i)) • geom (a i) := by
    funext n
    rw [spec_power,Finset.sum_apply]
    change L (fun i => geom (a i) n) = _
    conv => lhs;rw [← b.sum_repr (fun i => geom (a i) n)]
    simp only [map_sum,map_smul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e]
  exact Submodule.sum_mem _ fun i _ =>
    expSpace.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

open scoped NNReal ComplexOrder
theorem positive_fourth (U : (Matrix (Fin d) (Fin d) ℂ)) :
    ∃ X : (Matrix (Fin d) (Fin d) ℂ), Xᴴ = X ∧ U * Uᴴ = X^4 ∧
      ∀ p : probe d, (∀ n : ℕ, readPoly p ((U*Uᴴ)^n) = 0) → readPoly p X = 0 := by
  have hp := posSemidef_self_mul_conjTranspose U
  let F := Unitary.conjStarAlgAut ℂ _ hp.1.eigenvectorUnitary
  let a : Fin d → ℝ≥0 := fun i =>
    ⟨Real.sqrt (Real.sqrt (hp.1.eigenvalues i)),Real.sqrt_nonneg _⟩
  have h (i : Fin d) : geom (a i) 4 = (hp.1.eigenvalues i : ℂ) := by
    have e : (a i : ℝ)^4 = hp.1.eigenvalues i := by
      change (Real.sqrt (Real.sqrt (hp.1.eigenvalues i)))^4 = _
      rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (hp.eigenvalues_nonneg _)]
    unfold geom
    exact_mod_cast e
  have he : U * Uᴴ = specMat F a ^ 4 := by
    rw [spec_power]
    simp_rw [h]
    exact hp.1.spectral_theorem
  refine ⟨_,spec_star F a,he,fun p ht => ?_⟩
  have e := sample_four (exp_poly p (fun n => specMat F a ^ n) (spec_exp F a)) (by
    intro n
    rw [pow_mul,← he]
    exact ht n)
  simpa only [pow_one,Pi.zero_apply] using congrFun e 1

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

variable (B : DualFrame W (Fin m → ℂ)) (E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ))

def imageRep : B.G →* (Matrix (Fin d) (Fin d) ℂ) :=
  E.toAlgHom.toMonoidHom.comp ((Units.coeHom _).comp B.G.subtype)

theorem image_test (X : (Matrix (Fin d) (Fin d) ℂ)) (hu : IsUnit X)
    (h : ∀ p : probe d, (∀ g, readPoly p (imageRep B E g) = 0) → readPoly p X = 0) :
    ∃ g, imageRep B E g = X := by
  let u := (hu.map E.symm).unit
  have he : u.val = E.symm X := IsUnit.unit_spec _
  have hg : u ∈ B.G := by
    apply closed_extension B
    intro p hp
    let q := MvPolynomial.rename (fun l : Dual ℂ (End ℂ (Fin m → ℂ)) => l.comp E.symm.toLinearMap) p
    have eh (Y : (Matrix (Fin d) (Fin d) ℂ)) : readPoly q Y = test p (E.symm Y) := by
      unfold readPoly q test
      rw [MvPolynomial.eval_rename]
      rfl
    rw [he,← eh]
    apply h q
    intro g
    rw [eh]
    change test p (E.symm (E g.val.val)) = 0
    rw [E.symm_apply_apply]
    exact hp _ g.property
  exact ⟨⟨u,hg⟩,show E u.val = _ by rw [he,E.apply_symm_apply]⟩

def StarImage : Prop := ∀ g, ∃ h, imageRep B E h = (imageRep B E g)ᴴ

theorem image_polar (hs : StarImage B E) (g : B.G) : ∃ p, PolarStep (imageRep B E) g p := by
  obtain ⟨a,ha⟩ := hs g
  obtain ⟨X,hx,he,ht⟩ := positive_fourth (imageRep B E g)
  rw [← ha,← map_mul] at he ht
  have hu : IsUnit X := by
    apply (isUnit_pow_iff (by decide : (4 : ℕ) ≠ 0)).mp
    rw [← he]
    exact (Group.isUnit _).map _
  obtain ⟨p,hp⟩ := image_test B E X hu fun q hq => ht q (fun n => by
    rw [← map_pow]
    exact hq _)
  exact ⟨p,by rw [hp,hx],by rw [hp,← ha,← map_mul,he]⟩

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

variable (B : DualFrame W (Fin m → ℂ)) (E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ))

def adjHomeo (d : ℕ) : (Matrix (Fin d) (Fin d) ℂ) ≃ₜ (Matrix (Fin d) (Fin d) ℂ) where
  toFun X := Xᴴ
  invFun X := Xᴴ
  left_inv := conjTranspose_conjTranspose
  right_inv := conjTranspose_conjTranspose
  continuous_toFun := by change Continuous (star : (Matrix (Fin d) (Fin d) ℂ) → (Matrix (Fin d) (Fin d) ℂ));exact continuous_star
  continuous_invFun := by change Continuous (star : (Matrix (Fin d) (Fin d) ℂ) → (Matrix (Fin d) (Fin d) ℂ));exact continuous_star

def coordHomeo : ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) ≃ₜ (Matrix (Fin d) (Fin d) ℂ) :=
  (LinearMap.toContinuousLinearMap.symm.trans E.toLinearEquiv).toContinuousLinearEquiv.toHomeomorph

theorem paired_embedding : Topology.IsClosedEmbedding (paired (imageRep B E)) := by
  let e := coordHomeo E
  let f := MulOpposite.opHomeomorph.symm.trans (e.trans (adjHomeo d))
  have hi := (closed_op m).comp (group_closed B).isClosedEmbedding_subtypeVal
  exact (e.isClosedEmbedding.prodMap f.isClosedEmbedding).comp
    (Units.isClosedEmbedding_embedProduct.comp hi)

def AdjointBasis (B : DualFrame W (Fin m → ℂ)) : Prop :=
  ∃ E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin m) (Fin m) ℂ), StarImage B E

theorem polar_of_adjoint (h : AdjointBasis B) : PolarModel B.G := by
  obtain ⟨e,he⟩ := h
  exact ⟨_,_,paired_embedding B e,image_polar B e he⟩

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

def adjointSource (H : Subgroup L) : Subgroup L where
  carrier := {x | ∃ y ∈ H, ρ y = (ρ x)ᴴ}
  one_mem' := ⟨1,H.one_mem,by simp⟩
  mul_mem' := by
    rintro a b ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨v*u,H.mul_mem hv hu,by rw [map_mul,map_mul,he,hf,conjTranspose_mul]⟩
  inv_mem' := by
    rintro a ⟨u,hu,he⟩
    refine ⟨u⁻¹,H.inv_mem hu,?_⟩
    apply left_inv_eq_right_inv (a := ρ u)
    · rw [← map_mul,inv_mul_cancel,map_one]
    rw [he,← conjTranspose_mul,← map_mul,inv_mul_cancel,map_one,conjTranspose_one]

theorem adjoint_image (B : DualFrame W (Fin m → ℂ)) (E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ))
    (h : B.G ≤ adjointSource (E.toAlgHom.toMonoidHom.comp (Units.coeHom _)) B.G) :
    StarImage B E := by
  intro g
  obtain ⟨y,hy,hg⟩ := h g.property
  exact ⟨⟨y,hy⟩,hg⟩

end AmbientModels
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
local instance (d : ℕ) : TopologicalSpace (End ℂ (Fin d → ℂ))ˣ := analytic d
local instance (d : ℕ) : IsTopologicalGroup (End ℂ (Fin d → ℂ))ˣ := analytic_group
local instance (d : ℕ) : T2Space (End ℂ (Fin d → ℂ))ˣ := analytic_t2

open Matrix
variable (E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

def coords140 : (End ℂ (Fin m → ℂ))ˣ →* Matrix (Fin m) (Fin m) ℂ :=
  E.toAlgHom.toMonoidHom.comp (Units.coeHom _)

structure PinnedAdjoint (C : PinnedAction D) : Prop where
  lift : ∀ g, coords140 E (C.lift g⁻¹).val = (coords140 E (C.lift g).val)ᴴ
  torus : ∀ t, ∃ s, coords140 E (asGL m (D.target.t s)) = (coords140 E (asGL m (D.target.t t)))ᴴ
  roots : ∀ (b : Weight r) (u : ℂ → GLPoints m ℂ), RootMap D.target (neutral B) b u →
    ∀ z, ∃ (w : ℂ → GLPoints m ℂ) (y : ℂ), RootMap D.target (neutral B) (-b) w ∧
      coords140 E (asGL m (w y)) = (coords140 E (asGL m (u z)))ᴴ

variable {E}
theorem on_generators (h : PinnedAdjoint E C) (x : GLPoints m ℂ) (hx : x ∈ DualLeviGenerators R D) :
    asGL m x ∈ adjointSource (coords140 E) K.frame.G := by
  have hin (u : GLPoints m ℂ) (hu : u ∈ DualLeviGenerators R D) :
      asGL m u ∈ K.frame.G := by
    apply K.frame.sub
    rw [K.generated]
    exact ⟨u,Subgroup.subset_closure hu,rfl⟩
  rcases hx with ⟨t,rfl⟩|⟨a,b,u,z,hs,hp,hc,hr,rfl⟩
  · obtain ⟨s,he⟩ := h.torus t
    exact ⟨_,hin _ (Or.inl ⟨s,rfl⟩),he⟩
  rcases hr with hu|hu
  · obtain ⟨w,y,hw,he⟩ := h.roots _ _ hu z
    exact ⟨_,hin _ (Or.inr ⟨a,b,w,y,hs,hp,hc,Or.inr hw,rfl⟩),he⟩
  obtain ⟨w,y,hw,he⟩ := h.roots _ _ hu z
  rw [neg_neg] at hw
  exact ⟨_,hin _ (Or.inr ⟨a,b,w,y,hs,hp,hc,Or.inl hw,rfl⟩),he⟩

end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

open scoped NNReal ComplexOrder
theorem gram_factor (H : (Matrix (Fin d) (Fin d) ℂ)) (h : H.PosDef) :
    ∃ P : (Matrix (Fin d) (Fin d) ℂ)ˣ, P.valᴴ * P.val = H := by
  let F := Unitary.conjStarAlgAut ℂ _ h.1.eigenvectorUnitary
  let a : Fin d → ℝ≥0 := fun i => ⟨Real.sqrt (h.1.eigenvalues i),Real.sqrt_nonneg _⟩
  have hs (i : Fin d) : geom (a i) 2 = (h.1.eigenvalues i : ℂ) := by
    have e : (a i : ℝ)^2 = h.1.eigenvalues i := Real.sq_sqrt (h.eigenvalues_pos i).le
    unfold geom
    exact_mod_cast e
  have he : H = specMat F a ^ 2 := by
    rw [spec_power]
    simp_rw [hs]
    exact h.1.spectral_theorem
  have hu : IsUnit (specMat F a) :=
    (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (he ▸ h.isUnit)
  exact ⟨hu.unit,by rw [hu.unit_spec,spec_star,← pow_two,← he]⟩

def coordChange (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) : (Matrix (Fin d) (Fin d) ℂ) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ) where
  toFun X := P.val * X * P.inv
  invFun X := P.inv * X * P.val
  left_inv X := by simp [mul_assoc]
  right_inv X := by simp [mul_assoc]
  map_mul' X Y := by simp [mul_assoc]
  map_add' X Y := by simp [mul_add,add_mul]
  commutes' z := by simp [Algebra.algebraMap_eq_smul_one]

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

open scoped ComplexOrder
variable {L : Type} [Group L] [Fintype L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ)) (H : (Matrix (Fin d) (Fin d) ℂ))

def averaged : (Matrix (Fin d) (Fin d) ℂ) := ∑ g : L, (ρ g)ᴴ * H * ρ g

theorem averaged_pos (h : H.PosDef) : (averaged ρ H).PosDef := by
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro i _
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff ((Group.isUnit i).map ρ)).mpr h

theorem averaged_fixed (g : L) :
    (ρ g)ᴴ * averaged ρ H * ρ g = averaged ρ H := by
  unfold averaged
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun x => (ρ x)ᴴ * H * ρ x))
  apply Finset.sum_congr rfl
  intro i _
  change _ = (ρ (i*g))ᴴ * H * ρ (i*g)
  rw [map_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem averaged_inv (g : L) :
    (ρ g)ᴴ * averaged ρ H = averaged ρ H * ρ g⁻¹ := by
  calc
    _ = (ρ g)ᴴ * averaged ρ H * ρ g * ρ g⁻¹ := by
      rw [Matrix.mul_assoc _ (ρ g),← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]
    _ = _ := by rw [averaged_fixed]

theorem averaged_pair (X Y : (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ g, (ρ g * X * ρ g⁻¹)ᴴ * H = H * (ρ g * Y * ρ g⁻¹)) :
    Xᴴ * averaged ρ H = averaged ρ H * Y := by
  unfold averaged
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (fun M => (ρ i)ᴴ * M * ρ i) (h i)
  rw [← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc _ (ρ i⁻¹),← map_mul,
    inv_mul_cancel,map_one,Matrix.mul_one,conjTranspose_mul] at e
  simpa only [Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.mul_one] using e

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

theorem change_pair (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) (X Y H : (Matrix (Fin d) (Fin d) ℂ))
    (hp : P.valᴴ * P.val = H) (h : Xᴴ * H = H * Y) :
    coordChange P Y = (coordChange P X)ᴴ := by
  subst H
  have e := congrArg (fun M => P.invᴴ * M * P.inv) h
  have f : P.invᴴ * P.valᴴ = 1 := by rw [← conjTranspose_mul,P.val_inv,conjTranspose_one]
  change P.val * Y * P.inv = (P.val * X * P.inv)ᴴ
  rw [conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc P.invᴴ P.valᴴ,f,
    P.val_inv,Matrix.mul_one,Matrix.one_mul] at e ⊢
  exact e.symm

end AmbientModels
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
variable (E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

def barT (t : SplitPoints r ℂ) : SplitPoints r ℂ :=
  fun i => Units.map (starRingEnd ℂ).toMonoidHom (t i)

theorem bar_weight (t : SplitPoints r ℂ) (a : Weight r) :
    wtEval a (barT t) = Units.map (starRingEnd ℂ).toMonoidHom (wtEval a t) := by
  simp only [wtEval,barT,map_prod,map_zpow]

theorem character_separate (s t : SplitPoints r ℂ) (h : ∀ a, wtEval a s = wtEval a t) :
    s = t := by
  funext i
  simpa [wtEval,Pi.single_apply,apply_ite] using h (Pi.single i 1)

theorem torus_transport (C : PinnedAction D) (g : absoluteGaloisGroup F) (t : SplitPoints r ℂ) :
    ∃ s, dualConj (B := B) (C.lift g) (D.target.t t) = D.target.t s ∧
      dualConj (B := B) (C.lift g) (D.target.t (barT t)) = D.target.t (barT s) := by
  obtain ⟨s,hs,es⟩ := C.transport g t
  obtain ⟨u,hu,eu⟩ := C.transport g (barT t)
  refine ⟨s,hs,hu.trans (congrArg D.target.t (character_separate _ _ ?_))⟩
  intro a
  obtain ⟨b,rfl⟩ := (C.chars g).surjective a
  rw [eu,bar_weight,bar_weight,es]

theorem finite_lifts (C : PinnedAction D) : Finite C.lift.range := by
  let _ := B.finiteDelta
  refine Finite.of_injective (fun x : C.lift.range => B.proj x.val) ?_
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ e
  apply Subtype.ext
  apply C.factors
  rwa [← C.section_proj,← C.section_proj]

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
variable (E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

variable (C : PinnedAction D) (H : Matrix (Fin m) (Fin m) ℂ)

def outerRep : C.lift.range →* Matrix (Fin m) (Fin m) ℂ :=
  (coords140 E).comp (B.G.subtype.comp C.lift.range.subtype)

def matrixOf : GLPoints m ℂ →* Matrix (Fin m) (Fin m) ℂ :=
  (coords140 E).comp (asGL m).toMonoidHom

local instance finiteOuter : Fintype C.lift.range := by
  let _ := finite_lifts C
  exact Fintype.ofFinite _

def pulled := averaged (outerRep E C) H

theorem pulled_pos (h : H.PosDef) : (pulled E C H).PosDef := averaged_pos _ _ h

theorem pulled_lift (g : absoluteGaloisGroup F) :
    (coords140 E (C.lift g).val)ᴴ * pulled E C H =
      pulled E C H * coords140 E (C.lift g⁻¹).val := by
  rw [map_inv]
  exact averaged_inv (outerRep E C) H ⟨_,g,rfl⟩

theorem matrix_transport (g : B.G) (x : GLPoints m ℂ) :
    matrixOf E (dualConj (B := B) g x) =
      coords140 E g.val * matrixOf E x * coords140 E (g⁻¹).val := by
  change coords140 E (asGL m _) = _
  unfold dualConj
  simp only [map_mul,map_inv,MulEquiv.apply_symm_apply]
  rfl

theorem pulled_pair (x y : GLPoints m ℂ)
    (h : ∀ g, (matrixOf E (dualConj (B := B) (C.lift g) x))ᴴ * H =
        H * matrixOf E (dualConj (B := B) (C.lift g) y)) :
    (matrixOf E x)ᴴ * pulled E C H = pulled E C H * matrixOf E y := by
  apply averaged_pair
  rintro ⟨_,g,rfl⟩
  have hg := h g
  rw [matrix_transport,matrix_transport] at hg
  exact hg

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

open scoped Matrix.Norms.Operator
open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

theorem ray_zero (hu : RootMap T U b u) (z : ℂ) :
    HasDerivAt (fun t : ℝ => (u (z*t)).val) (z • velocity u) 0 := by
  have hd := velocity_deriv hu
  have h : HasDerivAt (fun t : ℂ => (u (z*t)).val) (z • velocity u) 0 := by
    have e : HasDerivAt (fun t => (u t).val) (velocity u) (z*0) := by simpa using hd
    exact e.scomp 0 (by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul z)
  change HasDerivAt (fun (t : ℂ) i j => (u (z*t)).val i j) (fun i j => (z • velocity u) i j) 0 at h
  change HasDerivAt (fun (t : ℝ) i j => (u (z*t)).val i j) (fun i j => (z • velocity u) i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  apply HasDerivAt.comp_ofReal (e := fun t => (u (z*t)).val i j)
  simpa using (hasDerivAt_pi.mp (hasDerivAt_pi.mp h i) j)

theorem ray_at (hu : RootMap T U b u) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (u (z*x)).val) ((z • velocity u) * (u (z*t)).val) t := by
  have a := (show HasDerivAt (fun x : ℝ => (u (z*x)).val) (z • velocity u) (t-t) by
    simpa using ray_zero hu z).comp_sub_const t t
  have e (x : ℝ) : (u (z*(x-t : ℝ))).val * (u (z*t)).val = (u (z*x)).val := by
    rw [← Units.val_mul,← hu.2.2.1,Complex.ofReal_sub,mul_sub,sub_add_cancel]
  simpa only [e] using! a.mul_const (u (z*t)).val

end PinForm
end
end ResearchSupport.Defs.Ramanujan.C3

namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}

open scoped Matrix.Norms.Operator
theorem constant_pair (f g : ℝ → (Matrix (Fin d) (Fin d) ℂ)) (X Y H : (Matrix (Fin d) (Fin d) ℂ))
    (hf : ∀ t, HasDerivAt f (X * f t) t)
    (hg : ∀ t, HasDerivAt g (-Y * g t) t)
    (h : Xᴴ * H = H * Y) (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) :
    (f 1)ᴴ * H * g 1 = H := by
  have hd (t : ℝ) : HasDerivAt (fun s => (f s)ᴴ * H * g s) 0 t := by
    have a : HasDerivAt (fun s => (f s)ᴴ) (X * f t)ᴴ t := by
      have e := hf t
      change HasDerivAt (fun s i j => f s i j) (fun i j => (X * f t) i j) t at e
      change HasDerivAt (fun s i j => star (f s j i)) (fun i j => star ((X * f t) j i)) t
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp e j) i).star
    have e := (a.mul_const H).mul (hg t)
    rw [conjTranspose_mul,Matrix.mul_assoc _ Xᴴ H,h,Matrix.neg_mul,Matrix.mul_neg] at e
    simpa only [Pi.mul_def,Matrix.mul_assoc,add_neg_cancel] using! e
  simpa only [hf₀,hg₀,conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0

end AmbientModels
end
end ResearchSupport.Defs.Ramanujan.C3
