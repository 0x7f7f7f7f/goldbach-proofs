import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Smooth
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Transfer

/-! The smooth source and its compact twisted averaging operators.
The span of relations here is taken inside the smooth source. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

variable [LocallyCompactSpace k]

theorem rt_mem (a : G) {v : G → ℂ} (hv : v ∈ D.S) : Avg.right G a v ∈ D.S := by
  let _ : TopologicalSpace G := TopologicalSpace.induced D.g inferInstance
  obtain ⟨ht,_,_,_,emb⟩ := model_topology D.gi D.hg
  change D.src v at hv
  refine ⟨fun b hb x => ?_,D.smooth_rt emb v hv.2 a⟩
  change v (b*x*a) = D.chi b * v (x*a)
  rw [mul_assoc,hv.1 _ hb]

def act : G →* Module.End ℂ ↥D.S where
  toFun a := (Avg.right G a).restrict (fun _ hv => D.rt_mem a hv)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Avg.right G 1 v.val = v.val
    rw [map_one]
    rfl
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Avg.right G (a*b) v.val = Avg.right G a (Avg.right G b v.val)
    rw [map_mul]
    rfl

theorem act_apply (a : G) (v : ↥D.S) (h : G) : (D.act a v).val h = v.val (h*a) := rfl

theorem acts (x : ↥D.S) (a : G) :
    ∃ y : ↥D.S, (∀ h, y.val h = x.val (h*a)) ∧ y = D.act a x :=
  ⟨D.act a x,fun _ => rfl,rfl⟩

theorem shift : IT.TranslationStable D.S :=
  fun x a => ⟨D.act a x,fun _ => rfl⟩

abbrev R := IT.relations D.act D.un D.xi

theorem rel_eq : D.R.map D.S.subtype = D.rel := by
  unfold R IT.relations
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext v
  constructor
  · rintro ⟨_,⟨a,ha,w,rfl⟩,rfl⟩
    exact ⟨a,ha,w.val,w.property,rfl⟩
  rintro ⟨a,ha,w,hw,rfl⟩
  exact ⟨_,⟨a,ha,⟨w,hw⟩,rfl⟩,rfl⟩

theorem mem_R (v : ↥D.S) : v ∈ D.R ↔ v.val ∈ D.rel := by
  rw [← D.rel_eq]
  constructor
  · exact fun h => ⟨v,h,rfl⟩
  rintro ⟨w,hw,he⟩
  exact (Subtype.ext (show w.val = v.val from he) : w = v) ▸ hw

omit [LocallyCompactSpace k] in
theorem H_stable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V)
    (a) (ha : a ∈ D.H) (x) (hx : x ∈ IT.relations ρ D.un D.xi) :
    ρ a x ∈ IT.relations ρ D.un D.xi :=
  IT.relations_stable ρ D.un D.H D.xi D.conj a ha x hx

theorem exists_avg :
    ∃ R : ℕ → (↥D.S →ₗ[ℂ] ↥D.S), ∀ m, IT.Average D.xi D.S (D.stages m) (R m) :=
  IT.averages_for_stages D.hn D.g D.sc D.hg D.ψ D.L _ D.add D.zero D.eps D.act
    LinearMap.id D.acts D.sm

def avg := D.exists_avg.choose

theorem isAvg (m : ℕ) : IT.Average D.xi D.S (D.stages m) (D.avg m) :=
  D.exists_avg.choose_spec m

omit [LocallyCompactSpace k] in
theorem sub (m) : D.stages m ≤ D.un := IT.stage_le _ _ m
omit [LocallyCompactSpace k] in
theorem mono : Monotone D.stages := IT.stage_mono _ _
omit [LocallyCompactSpace k] in
theorem union (a) (ha : a ∈ D.un) : ∃ m, a ∈ D.stages m :=
  (IT.stage_cover _ _ _).mp ha

theorem stage_conj (a) (ha : a ∈ D.H) (i) :
    ∃ j, ∀ b ∈ D.stages i, a*b*a⁻¹ ∈ D.stages j :=
  IT.stage_conj D.g D.sc D.hg a (fun u hu => (D.conj a ha u hu).1) i

theorem avg_mod (m : ℕ) (v : ↥D.S) : D.avg m v - v ∈ D.R :=
  (D.isAvg m).modulo D.act LinearMap.id D.acts (D.sub m) v

theorem avg_zero (v : ↥D.S) (hv : v ∈ D.R) : ∃ m, D.avg m v = 0 := by
  change v ∈ Submodule.span ℂ {x : ↥D.S | ∃ a ∈ D.un, ∃ y : ↥D.S, x = D.act a y - D.xi a • y} at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,x,rfl⟩ := hv
    obtain ⟨m,hm⟩ := D.union a ha
    have he := (D.isAvg m).inv x ((D.xi a)⁻¹ • D.act a x) a hm (by rfl)
    rw [map_smul,inv_smul_eq_iff₀ ((D.isAvg m).nonzero a hm)] at he
    exact ⟨m,by rw [map_sub,map_smul,he,sub_self]⟩
  | zero => exact ⟨0,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨max i j,?_⟩
    rw [map_add,← (D.isAvg _).absorb (D.isAvg i) (D.mono (le_max_left i j)) x,
      ← (D.isAvg _).absorb (D.isAvg j) (D.mono (le_max_right i j)) y,
      hi,hj,map_zero,add_zero]
  | smul c v _ hv =>
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,by rw [map_smul,hi,smul_zero]⟩

theorem data : IT.IntegralData D.r D.un D.stab D.xi D.S D.stages D.avg := by
  refine ⟨D.mono,D.sub,IT.stage_idx _ _ D.hg,D.shift,D.xi_one,D.xi_mul,D.stab_cov,
    fun i => ?_,D.isAvg⟩
  exact IT.finite_twist D.g _ _ (IT.stage_compact D.g D.sc D.hg i)
    (fun a ha b hb => D.xi_mul a ha.1 b hb.1)
    (IT.zeta_open _ _ _ _ _ D.add D.zero D.eps) D.S D.sm

end Setup
end TJ
