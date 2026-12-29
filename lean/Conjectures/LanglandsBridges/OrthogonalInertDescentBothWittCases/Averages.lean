import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Group.Basic
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Spherical
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames

/- 局部紧群的有限轨道平均、扭关系和递增紧子群。 -/

namespace LiuInert

noncomputable section
namespace IT

open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {ord : k → ℤ} {π : k} {g : G →* M k n} {a b : G}

def cap (q m : ℕ) (i j : I n) : ℝ :=
  (q : ℝ) ^ (((grade n n j : ℤ) - grade n n i) * m)

def Bound (g : G →* M k n) (q m : ℕ) (a : G) : Prop :=
  ∀ i j, ‖g a i j‖ ≤ cap q m i j

theorem cap_mul (s : Scale k q ord π) (m : ℕ) (i j l : I n) :
    cap q m i j * cap q m j l = cap q m i l := by
  unfold cap
  rw [← zpow_add₀ s.ds.pos.ne',← add_mul,add_comm,sub_add_sub_cancel]

theorem cap_pos (s : Scale k q ord π) (m : ℕ) (i j : I n) : 0 < cap q m i j :=
  zpow_pos s.ds.pos _

theorem bound_one (g : G →* M k n) (s : Scale k q ord π) (m : ℕ) : Bound g q m 1 := by
  intro i j
  rw [map_one,Matrix.one_apply]
  split
  · subst j
    simp only [norm_one,cap,sub_self,zero_mul,zpow_zero,le_refl]
  · rw [norm_zero]
    exact (cap_pos s _ _ _).le

theorem bound_mul (s : Scale k q ord π) {m : ℕ} (ha : Bound g q m a) (hb : Bound g q m b) :
    Bound g q m (a*b) := by
  intro i j
  rw [map_mul,Matrix.mul_apply]
  refine nsum s.ds.na _ _ (cap_pos s _ _ _).le ?_
  intro l _
  rw [norm_mul,← cap_mul s m i l j]
  exact mul_le_mul (ha i l) (hb l j) (norm_nonneg _) (cap_pos s _ _ _).le

theorem bound_inv (s : Scale k q ord π) {m : ℕ} (ha : U g a) (hb : Bound g q m a) :
    Bound g q m a⁻¹ := by
  intro i j
  induction j using WellFounded.induction (measure (grade n n)).wf with
  | h j ih =>
    have he := inv_entry ha i j
    rw [← eq_sub_iff_add_eq] at he
    rw [he,sub_eq_add_neg]
    refine (s.ds.na _ _).trans (max_le ?_ ?_)
    · simpa only [map_one,Matrix.one_apply] using bound_one g s m i j
    · rw [norm_neg]
      apply nsum s.ds.na _ _ (cap_pos s _ _ _).le
      intro l hl
      by_cases h : grade n n l < grade n n j
      · rw [norm_mul,← cap_mul s m i l j]
        exact mul_le_mul (ih l h) (hb l j) (norm_nonneg _) (cap_pos s _ _ _).le
      · rw [ha _ _ (le_of_not_gt h),ite_eq_right (Finset.ne_of_mem_erase hl),mul_zero,norm_zero]
        exact (cap_pos s _ _ _).le

def stage (g : G →* M k n) (s : Scale k q ord π) (m : ℕ) : Subgroup G where
  carrier := {a | U g a ∧ Bound g q m a}
  one_mem' := ⟨uone g,bound_one g s m⟩
  mul_mem' := fun x y => ⟨umul x.1 y.1,bound_mul s x.2 y.2⟩
  inv_mem' := fun x => ⟨uinv x.1,bound_inv s x.1 x.2⟩

theorem stage_le (g : G →* M k n) (s : Scale k q ord π) (m : ℕ) :
    stage g s m ≤ unip g := fun _ h => h.1

theorem stage_mono (g : G →* M k n) (s : Scale k q ord π) :
    Monotone (stage g s) := by
  intro m l h a ha
  refine ⟨ha.1,fun i j => ?_⟩
  by_cases hij : grade n n i ≤ grade n n j
  · apply (ha.2 i j).trans
    apply (zpow_le_zpow_iff_right₀ s.ds.big).mpr
    exact mul_le_mul_of_nonneg_left (by omega) (by omega)
  · have hne : i ≠ j := by rintro rfl; exact hij le_rfl
    rw [ha.1 _ _ (le_of_not_ge hij),ite_eq_right hne,norm_zero]
    exact (cap_pos s _ _ _).le

theorem stage_of_norm (g : G →* M k n) (s : Scale k q ord π) (m : ℕ) (a : G)
    (ha : U g a) (h : ∀ i j, ‖g a i j‖ ≤ (q : ℝ)^m) : a ∈ stage g s m := by
  refine ⟨ha,fun i j => ?_⟩
  by_cases hij : grade n n i < grade n n j
  · apply (h i j).trans
    rw [← zpow_natCast]
    apply (zpow_le_zpow_iff_right₀ s.ds.big).mpr
    exact le_mul_of_one_le_left (by omega) (by omega)
  · rw [ha _ _ (le_of_not_gt hij)]
    simpa only [map_one,Matrix.one_apply] using bound_one g s m i j

theorem stage_cover (g : G →* M k n) (s : Scale k q ord π) (a : G) :
    U g a ↔ ∃ m, a ∈ stage g s m := by
  constructor
  · intro ha
    obtain ⟨m,hm⟩ := s.finite_bound (fun i : I n × I n => g a i.1 i.2)
    exact ⟨m,stage_of_norm g s m a ha (fun i j => hm (i,j))⟩
  · rintro ⟨m,hm⟩
    exact hm.1

end IT
end

noncomputable section
namespace IT

open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {ord : k → ℤ} {π : k}

theorem continuous_Q : Continuous (Q : P k n → k) := by
  apply Continuous.add
  · exact continuous_finsetSum _ fun i _ =>
      (continuous_apply (e i)).mul (continuous_apply (f i))
  · exact (continuous_apply z).pow 2

theorem closed_model (g : G →* M k n) (hg : model g) : IsClosed (Set.range g) := by
  have he : Set.range g = {a | a.det = 1} ∩
      {a : M k n | ∀ x : P k n, Q (a.mulVec x) = Q x} := Set.ext hg
  rw [he]
  apply IsClosed.inter (isClosed_eq continuous_id.matrix_det continuous_const)
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq
    (continuous_Q.comp (continuous_id.matrix_mulVec continuous_const)) continuous_const

theorem closed_unipotent :
    IsClosed {a : M k n | ∀ i j, grade n n j ≤ grade n n i →
      a i j = if i = j then 1 else 0} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (continuous_id.matrix_elem i j) continuous_const

theorem stage_compact [LocallyCompactSpace k] (g : G →* M k n)
    (s : Scale k q ord π) (hg : model g) (m : ℕ) :
    IsCompact (g '' (stage g s m : Set G)) := by
  let _ : ProperSpace k := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  let S := {a : M k n | ∀ i j, ‖a i j‖ ≤ cap q m i j}
  have hc : IsCompact S := by
    have hb (i j : I n) : IsCompact {x : k | ‖x‖ ≤ cap q m i j} := by
      simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : k) (cap q m i j)
    exact isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => hb i j
  have he : g '' (stage g s m : Set G) =
      S ∩ (Set.range g ∩ {a : M k n | ∀ i j, grade n n j ≤ grade n n i →
        a i j = if i = j then 1 else 0}) := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨hb.2,Set.mem_range_self _,hb.1⟩
    · rintro ⟨ha,⟨b,rfl⟩,hb⟩
      exact ⟨b,⟨hb,ha⟩,rfl⟩
  rw [he]
  exact hc.inter_right ((closed_model g hg).inter closed_unipotent)

theorem stage_contains (g : G →* M k n) (s : Scale k q ord π)
    (S : Set G) (hU : ∀ a ∈ S, U g a) (hc : IsCompact (g '' S)) :
    ∃ m : ℕ, ∀ a ∈ S, a ∈ stage g s m := by
  have hb (i : I n × I n) : ∃ m : ℕ, ∀ a ∈ S, ‖g a i.1 i.2‖ ≤ (q : ℝ)^m := by
    have h : Continuous (fun x : M k n => ‖x i.1 i.2‖) := (continuous_id.matrix_elem _ _).norm
    obtain ⟨b,hb⟩ := hc.bddAbove_image h.continuousOn
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt b s.ds.big
    exact ⟨m,fun a ha => (hb (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ ha))).trans hm.le⟩
  choose m hm using hb
  refine ⟨Finset.univ.sup m,fun a ha => stage_of_norm g s _ a (hU a ha) ?_⟩
  intro i j
  exact (hm (i,j) a ha).trans ((pow_le_pow_iff_right₀ s.ds.big).mpr
    (Finset.le_sup (f := m) (Finset.mem_univ (i,j))))

end IT
end

namespace IT

variable {D W : Type} [Group D] [AddCommGroup W] [Module ℂ W]

theorem mean_zero_orbit (t : D →* Module.End ℂ W)
    (ht : ∀ w : W, (Set.range fun a => t a w).Finite) (a : D) (w : W) :
    MeanZero (fun k => t k (t a w - w)) := by
  let f (k : D) := t k w
  let S := Set.range fun b => shift b f
  have hs : Test S := by
    refine ⟨?_,?_,?_⟩
    · apply ((ht w).image fun z k => t k z).subset
      rintro _ ⟨b,rfl⟩
      exact ⟨t b w,Set.mem_range_self _,funext fun k => by simp only [shift,f,map_mul,mul_apply_eq_comp]⟩
    · rintro _ ⟨b,rfl⟩
      exact (ht w).subset fun _ ⟨k,hk⟩ => ⟨k*b,hk⟩
    · rintro _ ⟨b,rfl⟩ c
      exact ⟨c*b,funext fun x => by simp only [shift,mul_assoc]⟩
  have hf : f ∈ S := ⟨1,funext fun x => by simp [shift]⟩
  refine ⟨S,hs,?_⟩
  intro T _ c hc
  obtain ⟨e,he⟩ := hc a
  have h : ∑ i, f (c i * a) = ∑ i, f (c i) :=
    (Finset.sum_congr rfl fun i _ => (he i _ hf).symm).trans (Equiv.sum_comp e fun i => f (c i))
  simp only [f,map_mul,mul_apply_eq_comp] at h
  simp only [map_sub,Finset.sum_sub_distrib,h,sub_self]

theorem finite_mean_exists (t : D →* Module.End ℂ W)
    (ht : ∀ w : W, (Set.range fun a => t a w).Finite) (x : W) :
    ∃ y : W, (∀ a, t a y = y) ∧ MeanZero (fun k => t k (y - x)) ∧
      ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (c : T → D),
        y = (Fintype.card T : ℂ)⁻¹ • ∑ i, t (c i) x := by
  classical
  let T := ↥(Set.range fun a => t a x)
  let _ : Fintype T := (ht x).fintype
  let _ : Nonempty T := ⟨t 1 x,Set.mem_range_self _⟩
  let c (i : T) : D := i.property.choose
  have hc (i : T) : t (c i) x = i.val := i.property.choose_spec
  let m := (Fintype.card T : ℂ)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let y := m⁻¹ • ∑ i : T, t (c i) x
  refine ⟨y,?_,?_,T,inferInstance,inferInstance,c,rfl⟩
  · intro a
    let d : T → T := fun i => ⟨t a i.val,⟨a*c i,by simp only [map_mul,mul_apply_eq_comp,hc]⟩⟩
    have hd : Function.Injective d := by
      intro i j hij
      have he : t a i.val = t a j.val := congrArg Subtype.val hij
      have h := congrArg (t a⁻¹) he
      apply Subtype.ext
      simpa only [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] using h
    let e := Equiv.ofBijective d ⟨hd,Finite.surjective_of_injective hd⟩
    dsimp only [y]
    rw [map_smul,map_sum]
    simp only [hc]
    exact congrArg (fun w => m⁻¹ • w) (Equiv.sum_comp e fun i => i.val)
  · have hsum (s : Finset T) : MeanZero (fun k => t k (∑ i ∈ s, (t (c i) x - x))) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty,map_zero] using (meanZero_zero (D := D) (V := W))
      | @insert i s hi ih =>
        simpa only [Finset.sum_insert hi,map_add] using (mean_zero_orbit t ht (c i) x).add ih
    have he : y - x = m⁻¹ • (∑ i : T, (t (c i) x - x)) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,
        smul_sub,inv_smul_smul₀ hm]
    simp only [he,map_smul]
    exact (hsum Finset.univ).smul _


theorem finite_projection (t : D →* Module.End ℂ W)
    (ht : ∀ w : W, (Set.range fun a => t a w).Finite) :
    ∃ P : W →ₗ[ℂ] W, (∀ x a, t a (P x) = P x) ∧ (∀ x a, P (t a x) = P x) ∧
      ∀ x, ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (c : T → D),
        P x = (Fintype.card T : ℂ)⁻¹ • ∑ i, t (c i) x := by
  choose p hfixed hzero hform using finite_mean_exists t ht
  have uniq (x y : W) (hf : ∀ a, t a y = y) (hz : MeanZero (fun k => t k (y-x))) :
      p x = y := by
    have h := (hzero x).add (hz.smul (-1))
    apply sub_eq_zero.mp
    apply MeanZero.const (D := D)
    simpa only [neg_one_smul,← sub_eq_add_neg,sub_sub_sub_cancel_right,map_sub,
      hfixed,hf] using h
  let P : W →ₗ[ℂ] W := {
    toFun := p
    map_add' := by
      intro x y
      refine uniq _ _ (fun a => by rw [map_add,hfixed,hfixed]) ?_
      simpa only [add_sub_add_comm,map_add] using (hzero x).add (hzero y)
    map_smul' := by
      intro c x
      change p (c • x) = c • p x
      refine uniq _ _ (fun a => by rw [map_smul,hfixed]) ?_
      simpa only [← smul_sub,map_smul] using (hzero x).smul c }
  refine ⟨P,hfixed,?_,hform⟩
  intro x a
  change p (t a x) = p x
  symm
  refine uniq _ _ (hfixed _) ?_
  simpa only [← map_add,sub_add_sub_cancel] using
    (hzero (t a x)).add (mean_zero_orbit t ht a x)

end IT

namespace IT

variable {G V : Type} [Group G]

noncomputable def rot (ζ : G → ℂ) (a : G) (w : G → ℂ) (h : G) : ℂ := (ζ a)⁻¹ * w (h*a)

def FiniteTwist (ζ : G → ℂ) (X : Submodule ℂ (G → ℂ)) (A : Subgroup G) : Prop :=
  ∀ x : ↥X, (Set.range fun a : ↥A => rot ζ a.val x.val).Finite

structure Average (ζ : G → ℂ) (X : Submodule ℂ (G → ℂ)) (A : Subgroup G)
    (P : ↥X →ₗ[ℂ] ↥X) : Prop where
  nonzero : ∀ a ∈ A, ζ a ≠ 0
  eigen : ∀ x : ↥X, ∀ a ∈ A, ∀ h, (P x).val (h*a) = ζ a * (P x).val h
  inv : ∀ x y : ↥X, ∀ a ∈ A, y.val = rot ζ a x.val → P y = P x
  formula : ∀ x : ↥X, ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (a : T → G) (y : T → ↥X),
    (∀ i, a i ∈ A) ∧ (∀ i, (y i).val = rot ζ (a i) x.val) ∧
    P x = (Fintype.card T : ℂ)⁻¹ • ∑ i, y i

variable [AddCommGroup V] [Module ℂ V] {X : Submodule ℂ (G → ℂ)}
  {U A : Subgroup G} {ζ : G → ℂ}

theorem zeta_ne (hζ1 : ζ 1 = 1)
    (hζmul : ∀ a ∈ U, ∀ b ∈ U, ζ (a*b) = ζ a * ζ b)
    (a : G) (ha : a ∈ U) : ζ a ≠ 0 := by
  intro hz
  have h := hζmul a ha _ (U.inv_mem ha)
  rw [mul_inv_cancel,hζ1,hz,zero_mul] at h
  exact one_ne_zero h

theorem average (ρ : G →* Module.End ℂ V) (F : ↥X →ₗ[ℂ] V)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (hζ1 : ζ 1 = 1) (hζmul : ∀ a ∈ U, ∀ b ∈ U, ζ (a*b) = ζ a * ζ b)
    (hAU : A ≤ U) (hfinite : FiniteTwist ζ X A) :
    ∃ P, Average ζ X A P := by
  have hmem (a : ↥A) (x : ↥X) : rot ζ a.val x.val ∈ X := by
    obtain ⟨y,hy,_⟩ := hx x a.val
    have he : y.val = fun h => x.val (h*a.val) := funext hy
    exact X.smul_mem (ζ a.val)⁻¹ (show (fun h => x.val (h*a.val)) ∈ X from he ▸ y.property)
  let T (a : ↥A) : Module.End ℂ ↥X := {
    toFun := fun x => ⟨_,hmem a x⟩
    map_add' := by
      intro x y
      apply Subtype.ext
      exact funext fun h => mul_add _ _ _
    map_smul' := by
      intro c x
      apply Subtype.ext
      exact funext fun h => mul_left_comm _ _ _ }
  let t : ↥A →* Module.End ℂ ↥X := {
    toFun := T
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change rot ζ 1 x.val = x.val
      funext h
      simp only [rot,hζ1,inv_one,one_mul,mul_one]
    map_mul' := by
      intro a b
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change rot ζ (a.val*b.val) x.val = rot ζ a.val (rot ζ b.val x.val)
      funext h
      simp only [rot,hζmul _ (hAU a.property) _ (hAU b.property),mul_inv,mul_assoc] }
  have ht (x) : (Set.range fun a => t a x).Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    rw [← Set.range_comp]
    exact hfinite x
  obtain ⟨P,hfixed,hinv,hform⟩ := finite_projection t ht
  have hn (a) (ha : a ∈ A) : ζ a ≠ 0 := zeta_ne hζ1 hζmul a (hAU ha)
  refine ⟨P,hn,?_,?_,?_⟩
  · intro x a ha h
    have he : rot ζ a (P x).val = (P x).val := congrArg Subtype.val (hfixed x ⟨a,ha⟩)
    rw [← congrFun he h,rot,mul_inv_cancel_left₀ (hn a ha)]
  · intro x y a ha he
    have hy : y = t ⟨a,ha⟩ x := Subtype.ext he
    rw [hy,hinv]
  · intro x
    obtain ⟨I,_,_,c,he⟩ := hform x
    exact ⟨I,inferInstance,inferInstance,fun i => (c i).val,fun i => t (c i) x,
      fun i => (c i).property,fun i => rfl,he⟩

end IT

noncomputable section
namespace IT

open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}

def zetaArg (hn : 2 ≤ n) (L : P k n →ₗ[k] k) (c : A k n) (X : I n → I n → k) :=
  (∑ i : Fin (n-1), c i * X (e ⟨i.val,by omega⟩) (e ⟨i.val+1,by omega⟩)) +
    L (mid (fun j => X j (f ⟨n-1,by omega⟩)))

theorem continuous_zetaArg (hn : 2 ≤ n) (L : P k n →ₗ[k] k) (c : A k n) :
    Continuous (zetaArg hn L c) := by
  unfold zetaArg
  apply Continuous.add
  · apply continuous_finsetSum _ (fun i _ => ?_)
    exact continuous_const.mul ((continuous_apply _).comp (continuous_apply _))
  · apply L.continuous_on_pi.comp
    apply continuous_pi
    intro i
    by_cases h : grade n n i = n
    · simp only [mid,h,ite_true]
      exact (continuous_apply _).comp (continuous_apply _)
    · simp only [mid,ite_eq_right h]
      exact continuous_const

theorem zeta_open (hn : 2 ≤ n) (g : G →* M k n) (ψ : k → ℂ)
    (L : P k n →ₗ[k] k) (c : A k n) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (h0 : ψ 0 = 1) (heps : ∃ ε : ℝ, 0 < ε ∧ ∀ x : k, ‖x‖ < ε → ψ x = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : G, (∀ i j, ‖(g a - 1) i j‖ < δ) → ζ hn g ψ L c a = 1 := by
  obtain ⟨ε,hε,hψ'⟩ := heps
  let X (a : G) : I n → I n → k := g a
  let u := zetaArg hn L c
  have hc : ContinuousAt u (X 1) := (continuous_zetaArg hn L c).continuousAt
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ,hδ,fun a ha => ?_⟩
  have hs : dist (X a) (X 1) < δ := by
    rw [dist_eq_norm,pi_norm_lt_iff hδ]
    intro i
    rw [pi_norm_lt_iff hδ]
    intro j
    change ‖(g a - g 1) i j‖ < δ
    rw [map_one]
    exact ha i j
  have h := hd hs
  rw [dist_eq_norm] at h
  change ψ (u (X a)) = 1
  rw [← sub_add_cancel (u (X a)) (u (X 1)),hψ,hψ' _ h,one_mul]
  exact zeta_one hn g ψ L c h0

theorem finite_twist {J : Type} [Fintype J] [DecidableEq J] (g : G →* Matrix J J k)
    (A : Subgroup G) (ζ : G → ℂ) (hc : IsCompact (g '' (A : Set G)))
    (hζ : ∀ a ∈ A, ∀ b ∈ A, ζ (a*b) = ζ a * ζ b)
    (hε : ∃ ε : ℝ, 0 < ε ∧ ∀ a : G, (∀ i j, ‖(g a - 1) i j‖ < ε) → ζ a = 1)
    (X : Submodule ℂ (G → ℂ))
    (hsmooth : ∀ x : ↥X, ∃ ε : ℝ, 0 < ε ∧ ∀ h : G, (∀ i j, ‖(g h - 1) i j‖ < ε) →
      ∀ a, x.val (a*h) = x.val a) : FiniteTwist ζ X A := by
  classical
  intro x
  obtain ⟨ε,hε,hz⟩ := hε
  obtain ⟨δ,hδ,hx⟩ := hsmooth x
  let U (a : ↥A) := {Y : Matrix J J k | ∀ i j, ‖(g (a.val⁻¹) * Y - 1) i j‖ < min ε δ}
  have ho (a : ↥A) : IsOpen (U a) := by
    have h : Continuous (fun Y : Matrix J J k => g (a.val⁻¹) * Y - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (h.matrix_elem i j).norm continuous_const
  have hu : g '' (A : Set G) ⊆ ⋃ a, U a := by
    rintro _ ⟨a,ha,rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨a,ha⟩,fun i j => ?_⟩
    rw [← map_mul,inv_mul_cancel,map_one,sub_self,Matrix.zero_apply,norm_zero]
    exact lt_min hε hδ
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hu
  apply (s.finite_toSet.image (fun a : ↥A => rot ζ a.val x.val)).subset
  rintro _ ⟨b,rfl⟩
  obtain ⟨a,ha,hu⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_image_of_mem _ b.property))
  have he (i j) : ‖(g (a.val⁻¹*b.val)-1) i j‖ < min ε δ := by rw [map_mul];exact hu i j
  have hz' := hζ a.val a.property _ (A.mul_mem (A.inv_mem a.property) b.property)
  rw [hz _ (fun i j => (lt_min_iff.mp (he i j)).1),mul_inv_cancel_left,mul_one] at hz'
  refine ⟨a,ha,funext fun h => ?_⟩
  have hh := hx _ (fun i j => (lt_min_iff.mp (he i j)).2) (h*a.val)
  rw [mul_assoc,mul_inv_cancel_left] at hh
  simp only [rot,hz',hh]

end IT
end

namespace IT

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {X : Submodule ℂ (G → ℂ)} {U A B : Subgroup G} {ζ : G → ℂ}
  {P Q : ↥X →ₗ[ℂ] ↥X}

theorem Average.push_mod (hP : Average ζ X A P) (x : ↥X) (L : ↥X →ₗ[ℂ] V)
    (w : V) (S : Submodule ℂ V)
    (h : ∀ y : ↥X, ∀ a ∈ A, y.val = rot ζ a x.val → L y - w ∈ S) :
    L (P x) - w ∈ S := by
  obtain ⟨T,_,_,a,y,ha,hy,hf⟩ := hP.formula x
  have hn : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : L (P x) - w = (Fintype.card T : ℂ)⁻¹ • ∑ i, (L (y i) - w) := by
    rw [hf,map_smul,map_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_sub,inv_smul_smul₀ hn]
  rw [he]
  exact S.smul_mem _ (S.sum_mem fun i _ => h (y i) (a i) (ha i) (hy i))

theorem Average.push (hP : Average ζ X A P) (x : ↥X) (L : ↥X →ₗ[ℂ] V)
    (w : V) (h : ∀ y : ↥X, ∀ a ∈ A, y.val = rot ζ a x.val → L y = w) :
    L (P x) = w := by
  apply sub_eq_zero.mp
  exact show L (P x) - w ∈ (⊥ : Submodule ℂ V) from
    hP.push_mod x L w ⊥ (fun y a ha hy => sub_eq_zero.mpr (h y a ha hy))

theorem Average.zero (hP : Average ζ X A P) (x : ↥X) (h : G)
    (hz : ∀ a ∈ A, x.val (h*a) = 0) : (P x).val h = 0 := by
  apply hP.push x ((LinearMap.proj h).comp X.subtype) 0
  intro y a ha he
  change y.val h = 0
  rw [he,rot,hz _ ha,mul_zero]

theorem Average.absorb (hP : Average ζ X A P) (hQ : Average ζ X B Q) (hBA : B ≤ A)
    (x : ↥X) : P (Q x) = P x :=
  hQ.push x P (P x) (fun y a ha hy => hP.inv x y a (hBA ha) hy)

theorem Average.fixes (hP : Average ζ X A P) (x : ↥X)
    (hx : ∀ a ∈ A, ∀ h, x.val (h*a) = ζ a * x.val h) : P x = x := by
  apply hP.push x LinearMap.id x
  intro y a ha hy
  apply Subtype.ext
  change y.val = x.val
  rw [hy]
  funext h
  rw [rot,hx a ha,inv_mul_cancel_left₀ (hP.nonzero a ha)]

theorem Average.unique (hP : Average ζ X A P) (hQ : Average ζ X A Q) : P = Q := by
  apply LinearMap.ext
  intro x
  exact (hP.absorb hQ le_rfl x).symm.trans (hP.fixes _ (hQ.eigen x))

def relations (ρ : G →* Module.End ℂ V) (U : Subgroup G) (ζ : G → ℂ) : Submodule ℂ V :=
  Submodule.span ℂ {z : V | ∃ a : G, a ∈ U ∧ ∃ w : V, z = ρ a w - ζ a • w}

theorem Average.modulo (hP : Average ζ X A P)
    (ρ : G →* Module.End ℂ V) (F : ↥X →ₗ[ℂ] V)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (hAU : A ≤ U) (x : ↥X) : F (P x) - F x ∈ relations ρ U ζ := by
  apply hP.push_mod x F (F x)
  intro y a ha hy
  obtain ⟨z,hz,hF⟩ := hx x a
  have he : y = (ζ a)⁻¹ • z := by
    apply Subtype.ext
    funext h
    change y.val h = (ζ a)⁻¹ * z.val h
    rw [hy,rot,hz]
  have hm : ρ a (F x) - ζ a • F x ∈ relations ρ U ζ :=
    Submodule.subset_span ⟨a,hAU ha,F x,rfl⟩
  have hs := (relations ρ U ζ).smul_mem (ζ a)⁻¹ hm
  rw [smul_sub,inv_smul_smul₀ (hP.nonzero a ha)] at hs
  rw [he,map_smul,hF]
  exact hs

end IT

namespace IT

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  {X : Submodule ℂ (G → ℂ)} {A B : Subgroup G} {ζ : G → ℂ}
  {P Q : ↥X →ₗ[ℂ] ↥X}

theorem Average.move (hP : Average ζ X A P) (hQ : Average ζ X B Q)
    (ρ : G →* Module.End ℂ V) (F : ↥X →ₗ[ℂ] V)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (g : G) (hc : ∀ b ∈ B, g*b*g⁻¹ ∈ A ∧ ζ (g*b*g⁻¹) = ζ b)
    (x y z : ↥X) (hy : ∀ h, y.val h = x.val (h*g))
    (hz : ∀ h, z.val h = (Q x).val (h*g)) : P z = P y := by
  have ht (w : ↥X) : (fun h => w.val (h*g)) ∈ X := by
    obtain ⟨u,hu,_⟩ := hx w g
    exact (funext hu : u.val = fun h => w.val (h*g)) ▸ u.property
  let t : ↥X →ₗ[ℂ] ↥X := {
    toFun := fun w => ⟨_,ht w⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he : z = t (Q x) := Subtype.ext (funext hz)
  rw [he]
  apply hQ.push x (P.comp t) (P y)
  intro w b hb hw
  apply hP.inv y (t w) (g*b*g⁻¹) (hc b hb).1
  funext h
  change w.val (h*g) = _
  rw [hw,rot,rot,hy,(hc b hb).2]
  simp only [mul_assoc,inv_mul_cancel,mul_one]

theorem Average.conjugate (hP : Average ζ X A P) (hQ : Average ζ X B Q)
    (ρ : G →* Module.End ℂ V) (F : ↥X →ₗ[ℂ] V)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (g : G) (hc : ∀ b ∈ B, g*b*g⁻¹ ∈ A ∧ ζ (g*b*g⁻¹) = ζ b)
    (hd : ∀ a ∈ A, g⁻¹*a*g ∈ B ∧ ζ (g⁻¹*a*g) = ζ a)
    (x y z : ↥X) (hy : ∀ h, y.val h = x.val (h*g))
    (hz : ∀ h, z.val h = (Q x).val (h*g)) : z = P y := by
  rw [← hP.move hQ ρ F hx g hc x y z hy hz]
  symm
  apply hP.fixes
  intro a ha h
  rw [hz,hz,← (hd a ha).2,← hQ.eigen x _ (hd a ha).1]
  simp only [mul_assoc,mul_inv_cancel_left]

end IT

noncomputable section
namespace IT

open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {ord : k → ℤ} {π : k}

theorem stage_conj [LocallyCompactSpace k] (g : G →* M k n) (s : Scale k q ord π)
    (hg : model g) (h : G) (hh : ∀ a, U g a → U g (h*a*h⁻¹)) (m : ℕ) :
    ∃ l : ℕ, ∀ a ∈ stage g s m, h*a*h⁻¹ ∈ stage g s l := by
  let S := (fun a => h*a*h⁻¹) '' (stage g s m : Set G)
  have hU : ∀ x ∈ S, U g x := by
    rintro _ ⟨a,ha,rfl⟩
    exact hh a ha.1
  have hc : IsCompact (g '' S) := by
    have he : g '' S = (fun X => g h * X * g h⁻¹) '' (g '' (stage g s m : Set G)) := by
      simp only [S,Set.image_image,map_mul]
    rw [he]
    exact (stage_compact g s hg m).image ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨l,hl⟩ := stage_contains g s S hU hc
  exact ⟨l,fun a ha => hl _ ⟨a,ha,rfl⟩⟩

theorem small_integral (g : G →* M k n) (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (a : G) (ha : ∀ i j, ‖(g a - 1) i j‖ < 1) : K g a := by
  intro i j
  have h := (hu ((g a - 1) i j) ((1 : M k n) i j)).trans
    (max_le (ha i j).le (show ‖(1 : M k n) i j‖ ≤ 1 from by
      simpa only [map_one] using kone g i j))
  simpa only [Matrix.sub_apply,sub_add_cancel] using h

theorem small_of_open (g : G →* M k n) (W : Set (M k n)) (ho : IsOpen W) (h1 : 1 ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : G, (∀ i j, ‖(g a - 1) i j‖ < ε) → g a ∈ W := by
  let e : (I n → I n → k) → M k n := fun x => Matrix.of x
  have he : Continuous e := continuous_matrix fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  let z : I n → I n → k := (1 : M k n)
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp (ho.preimage he) z h1
  refine ⟨ε,hε,fun a ha => ?_⟩
  let x : I n → I n → k := g a
  apply show x ∈ Metric.ball z ε → g a ∈ W from fun h => hs h
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
  intro i
  rw [pi_norm_lt_iff hε]
  exact ha i

theorem smooth_orbit (g : G →* M k n) (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (φ : G → ℂ) (hφ : ∀ a l, K g l → φ (a*l) = φ a)
    (x : G → ℂ) (hx : x ∈ Submodule.span ℂ (Set.range fun a h => φ (h*a))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : G, (∀ i j, ‖(g h - 1) i j‖ < ε) →
      ∀ b, x (b*h) = x b := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    let W := {X : M k n | ∀ i j, ‖(g a⁻¹ * X * g a - 1) i j‖ < 1}
    have ho : IsOpen W := by
      have hc : Continuous (fun X : M k n => g a⁻¹ * X * g a - 1) :=
        ((continuous_const.mul continuous_id).mul continuous_const).sub continuous_const
      simp only [W,Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt (hc.matrix_elem i j).norm continuous_const
    have h1 : 1 ∈ W := by
      intro i j
      rw [mul_one,← map_mul,inv_mul_cancel,map_one,sub_self,Matrix.zero_apply,norm_zero]
      exact zero_lt_one
    obtain ⟨ε,hε,hs⟩ := small_of_open g W ho h1
    refine ⟨ε,hε,fun h hh b => ?_⟩
    have hk := small_integral g hu (a⁻¹*h*a) (by rw [map_mul,map_mul];exact hs h hh)
    simpa only [mul_assoc,mul_inv_cancel_left] using hφ (b*a) _ hk
  | zero => exact ⟨1,zero_lt_one,fun _ _ _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨ε,hε,hx⟩ := hx
    obtain ⟨δ,hδ,hy⟩ := hy
    refine ⟨min ε δ,lt_min hε hδ,fun h hh b => ?_⟩
    exact congrArg₂ (· + ·) (hx h (fun i j => (lt_min_iff.mp (hh i j)).1) b)
      (hy h (fun i j => (lt_min_iff.mp (hh i j)).2) b)
  | smul c x _ hx =>
    obtain ⟨ε,hε,hx⟩ := hx
    exact ⟨ε,hε,fun h hh b => congrArg (c • ·) (hx h hh b)⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] {X : Submodule ℂ (G → ℂ)}

theorem averages_for_stages [LocallyCompactSpace k] (hn : 2 ≤ n)
    (g : G →* M k n) (s : Scale k q ord π) (hg : model g)
    (ψ : k → ℂ) (L : P k n →ₗ[k] k) (c : A k n)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (h0 : ψ 0 = 1)
    (heps : ∃ ε : ℝ, 0 < ε ∧ ∀ x : k, ‖x‖ < ε → ψ x = 1)
    (ρ : G →* Module.End ℂ V) (F : ↥X →ₗ[ℂ] V)
    (hx : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ h, y.val h = x.val (h*a)) ∧ F y = ρ a (F x))
    (hsmooth : ∀ x : ↥X, ∃ ε : ℝ, 0 < ε ∧ ∀ h : G, (∀ i j, ‖(g h - 1) i j‖ < ε) →
      ∀ a, x.val (a*h) = x.val a) :
    ∃ T : ℕ → (↥X →ₗ[ℂ] ↥X), ∀ m, Average (ζ hn g ψ L c) X (stage g s m) (T m) := by
  apply Classical.axiomOfChoice
  intro m
  have hm := zeta_mul hn g ψ L c hψ
  have he := zeta_open hn g ψ L c hψ h0 heps
  have ht := finite_twist g (stage g s m) (ζ hn g ψ L c) (stage_compact g s hg m)
    (fun a ha b hb => hm a ha.1 b hb.1) he X hsmooth
  exact average (U := unip g) ρ F hx (zeta_one hn g ψ L c h0) hm (stage_le g s m) ht

end IT
end

namespace IT

open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G]

theorem compact_relIndex {J : Type} [Fintype J] [DecidableEq J]
    (g : G →* Matrix J J k) {A B : Subgroup G} (hc : IsCompact (g '' (B : Set G)))
    (hs : ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ B, (∀ i j, ‖(g b - 1) i j‖ < ε) → b ∈ A) :
    A.relIndex B ≠ 0 := by
  classical
  obtain ⟨ε,hε,hs⟩ := hs
  let W (a : ↥B) := {Y : Matrix J J k | ∀ i j, ‖(g (a.val⁻¹) * Y - 1) i j‖ < ε}
  have ho (a : ↥B) : IsOpen (W a) := by
    have h : Continuous (fun Y : Matrix J J k => g (a.val⁻¹) * Y - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    simp only [W,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (h.matrix_elem i j).norm continuous_const
  have hu : g '' (B : Set G) ⊆ ⋃ a, W a := by
    rintro _ ⟨a,ha,rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨a,ha⟩,fun i j => ?_⟩
    rw [← map_mul,inv_mul_cancel,map_one,sub_self,Matrix.zero_apply,norm_zero]
    exact hε
  obtain ⟨s,h⟩ := hc.elim_finite_subcover W ho hu
  let e : ↥s → ↥B ⧸ A.subgroupOf B := fun i => QuotientGroup.mk i.val
  have he : Function.Surjective e := by
    intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a,ha,hw⟩ := Set.mem_iUnion₂.mp (h (Set.mem_image_of_mem _ b.property))
    refine ⟨⟨a,ha⟩,QuotientGroup.eq.mpr ?_⟩
    exact hs (a.val⁻¹*b.val) (B.mul_mem (B.inv_mem a.property) b.property)
      (by rw [map_mul];exact hw)
  let _ : Finite (↥B ⧸ A.subgroupOf B) := Finite.of_surjective e he
  exact (Nat.card_pos (α := ↥B ⧸ A.subgroupOf B)).ne'

theorem stage_idx [LocallyCompactSpace k] {n q : ℕ} {ord : k → ℤ} {π : k}
    (g : G →* M k n) (s : Scale k q ord π) (hg : model g) (i j : ℕ) :
    (stage g s i).relIndex (stage g s j) ≠ 0 := by
  apply compact_relIndex g (stage_compact g s hg j)
  refine ⟨1,zero_lt_one,fun a ha hx => ?_⟩
  apply stage_mono g s (Nat.zero_le i)
  exact stage_of_norm g s 0 a ha.1 (by rw [pow_zero];exact small_integral g s.ds.na a hx)

end IT

namespace IT

variable {G : Type} [Group G] {A : ℕ → Subgroup G} {b c : G} {μ ν : ℂ}

theorem Modulus.eventual (h : Modulus A b μ) (hmono : Monotone A)
    (hf : ∀ i j, (A i).relIndex (A j) ≠ 0) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ l ≥ m, pull b (A m) ≤ A l →
      ((pull b (A m)).relIndex (A l) : ℂ) = μ * ((A m).relIndex (A l) : ℂ) := by
  obtain ⟨i,j,hij,hb,he⟩ := h
  refine ⟨max i j,fun m hm l hl hml => ?_⟩
  have him := hmono ((le_max_left _ _).trans hm)
  have hjl := hmono (((le_max_right _ _).trans hm).trans hl)
  have hn : ((A i).relIndex (A m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hf _ _)
  apply mul_left_cancel₀ hn
  calc
    _ = ((pull b (A i)).relIndex (A l) : ℂ) := by
      rw [index_tower (pull_mono b him) hml,pull_index]
    _ = μ * ((A i).relIndex (A l) : ℂ) := by
      rw [index_tower hb hjl,index_tower hij hjl,← mul_assoc,he,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hf _ _))]
    _ = _ := by rw [index_tower him (hmono hl),mul_left_comm]

theorem Modulus.mul (hb : Modulus A b μ) (hc : Modulus A c ν) (hmono : Monotone A)
    (hf : ∀ i j, (A i).relIndex (A j) ≠ 0)
    (hb' : ∀ i, ∃ j, pull b (A i) ≤ A j)
    (hc' : ∀ i, ∃ j, pull c (A i) ≤ A j) : Modulus A (b*c) (μ*ν) := by
  obtain ⟨i,hi⟩ := hb.eventual hmono hf
  obtain ⟨j,hj⟩ := hc.eventual hmono hf
  obtain ⟨d,hd⟩ := hb' i
  let m := max d (max i j)
  have him : i ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hjm : j ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hbm : pull b (A i) ≤ A m := hd.trans (hmono (le_max_left _ _))
  obtain ⟨e,he⟩ := hc' m
  let l := max m e
  have hml : m ≤ l := le_max_left _ _
  have hcl : pull c (A m) ≤ A l := he.trans (hmono (le_max_right _ _))
  have hbc : pull (b*c) (A i) ≤ A l := by
    rw [pull_mul]
    exact (pull_mono c hbm).trans hcl
  refine ⟨i,l,hmono (him.trans hml),hbc,?_⟩
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (hf i l))).mpr
  rw [pull_mul,index_tower (pull_mono c hbm) hcl,pull_index,
    hi _ le_rfl _ him hbm,hj _ hjm _ hml hcl,index_tower (hmono him) (hmono hml),
    mul_mul_mul_comm]

theorem Modulus.unique (hμ : Modulus A b μ) (hν : Modulus A b ν) (hmono : Monotone A)
    (hf : ∀ i j, (A i).relIndex (A j) ≠ 0)
    (hb : ∀ i, ∃ j, pull b (A i) ≤ A j) : μ = ν := by
  obtain ⟨i,hi⟩ := hμ.eventual hmono hf
  obtain ⟨j,hj⟩ := hν.eventual hmono hf
  obtain ⟨l,hl⟩ := hb (max i j)
  have hp := hl.trans (hmono (le_max_right (max i j) l))
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (hf _ _))
    ((hi _ (le_max_left _ _) _ (le_max_left _ _) hp).symm.trans
      (hj _ (le_max_right _ _) _ (le_max_left _ _) hp))

end IT

noncomputable section
namespace Inert

open Topology
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n}

theorem model_topology [LocallyCompactSpace k] (gi : Function.Injective g) (hg : model g) :
    let _ : TopologicalSpace G := TopologicalSpace.induced g inferInstance
    IsTopologicalGroup G ∧ T2Space G ∧ LocallyCompactSpace G ∧ SecondCountableTopology G ∧
    IsClosedEmbedding g := by
  let _ : ProperSpace k := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  let _ : TopologicalSpace G := TopologicalSpace.induced g inferInstance
  let _ : LocallyCompactSpace (M k n) := inferInstanceAs (LocallyCompactSpace (I n → I n → k))
  let _ : SecondCountableTopology (M k n) := inferInstanceAs (SecondCountableTopology (I n → I n → k))
  have emb : IsClosedEmbedding g := ⟨⟨⟨rfl⟩,gi⟩,IT.closed_model g hg⟩
  have cg := emb.continuous
  refine ⟨?_,emb.isEmbedding.t2Space,emb.locallyCompactSpace,
    emb.isEmbedding.isInducing.secondCountableTopology,emb⟩
  have he : (fun a : G => g a⁻¹) = (fun a => (g a).adjugate) := by
    funext a
    rw [ginv]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_adjugate,md hg,one_smul]
  exact { continuous_inv := continuous_induced_rng.mpr (he.symm ▸ cg.matrix_adjugate :
            Continuous (fun a : G => g a⁻¹))
          continuous_mul := continuous_induced_rng.mpr (by
            change Continuous (fun x : G × G => g (x.1*x.2))
            simp_rw [map_mul]
            exact (cg.comp continuous_fst).matrix_mul (cg.comp continuous_snd)) }

variable [TopologicalSpace G]

theorem Kcompact [LocallyCompactSpace k] (hg : model g) (emb : IsClosedEmbedding g) :
    IsCompact {x | K g x} := by
  let _ : ProperSpace k := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  rw [emb.isEmbedding.isInducing.isCompact_iff]
  let T := {a : M k n | ∀ i j, ‖a i j‖ ≤ 1}
  have hT : IsCompact T := by
    have hi : IsCompact {x : k | ‖x‖ ≤ 1} := by
      simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : k) 1
    exact isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => hi
  have he : g '' {x | K g x} = T ∩ Set.range g := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨hu,Set.mem_range_self _⟩
    rintro ⟨hx,u,rfl⟩
    exact ⟨u,hx,rfl⟩
  rw [he]
  exact hT.inter_right (IT.closed_model g hg)

theorem triClosed (hg : model g) (cg : Continuous g) (p : I n → ℕ) :
    IsClosed (triSub p hg : Set G) := by
  change IsClosed {x : G | ∀ i j : I n, p j < p i → g x i j = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (cg.matrix_elem i j) continuous_const

theorem closed_support [IsTopologicalGroup G] (cg : Continuous g) {f : G → ℂ}
    (hf : ∃ ε : ℝ, 0 < ε ∧ ∀ h : G, (∀ i j, ‖(g h - 1) i j‖ < ε) → ∀ a, f (a*h) = f a) :
    IsClosed {x | f x ≠ 0} := by
  obtain ⟨ε,hε,hh⟩ := hf
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change ¬ f x ≠ 0 at hx
  have hz := not_not.mp hx
  let T := {a : G | ∀ i j, ‖(g (x⁻¹*a)-1) i j‖ < ε}
  have ho : IsOpen T := by
    have hc : Continuous (fun a : G => g (x⁻¹*a)-1) :=
      (cg.comp (continuous_const.mul continuous_id)).sub continuous_const
    simp only [T,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (hc.matrix_elem i j).norm continuous_const
  refine ⟨T,?_,ho,?_⟩
  · intro a ha
    have he := hh (x⁻¹*a) ha x
    rw [mul_inv_cancel_left,hz] at he
    exact fun hn => hn he
  intro i j
  rw [inv_mul_cancel,map_one,sub_self,Matrix.zero_apply,norm_zero]
  exact hε

end Inert
end

end LiuInert
