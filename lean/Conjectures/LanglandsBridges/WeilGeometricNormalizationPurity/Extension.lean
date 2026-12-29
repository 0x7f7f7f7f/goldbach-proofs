import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.DenseEmbedding
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Analysis.Normed.Group.Ultra
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Closure

/- 从稠密子群向紧全不连通群延拓。用特征多项式递推控制双向幂，用图像闭包证明连续延拓并保留系数域。 -/

section
noncomputable section
namespace WeilNormalization

variable {k J W : Type} [Field k] [Group J] {n : ℕ}

def Based (A : J →* Mat k n) (F : ℕ → Subfield k) (r : W → J) : Prop :=
  ∃ i, ∀ w t, pts A (r w) t ∈ F i

theorem coeff_mul_mem (A : J →* Mat k n) (B : Subfield k) {x y : J}
    (hx : ∀ i j, A x i j ∈ B) (hy : ∀ i j, A y i j ∈ B) :
    ∀ i j, A (x * y) i j ∈ B := by
  intro i j
  rw [map_mul, Matrix.mul_apply]
  exact B.sum_mem fun a _ => B.mul_mem (hx i a) (hy a j)

def coeffSubgroup (A : J →* Mat k n) (B : Subfield k) : Subgroup J where
  carrier := {x : J | (∀ i j, A x i j ∈ B) ∧ ∀ i j, A (x⁻¹) i j ∈ B}
  one_mem' := by
    have h : ∀ i j, A 1 i j ∈ B := by
      intro i j
      rw [map_one, Matrix.one_apply]
      split
      · exact B.one_mem
      · exact B.zero_mem
    exact ⟨h, by rw [inv_one]; exact h⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨coeff_mul_mem A B hx.1 hy.1, by
      rw [mul_inv_rev]
      exact coeff_mul_mem A B hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem coeff_iff (A : J →* Mat k n) (B : Subfield k) (x : J) :
    x ∈ coeffSubgroup A B ↔ ∀ t, pts A x t ∈ B := by
  constructor
  · intro hx t
    rcases t with ⟨b, i, j⟩
    cases b
    · exact hx.2 i j
    · exact hx.1 i j
  · intro h
    exact ⟨fun i j => h (true, i, j), fun i j => h (false, i, j)⟩

theorem based_zpow (A : J →* Mat k n) (F : ℕ → Subfield k) (hF : Monotone F)
    (hcov : ∀ x : k, ∃ i, x ∈ F i) (s : J) (d : W → ℤ) :
    Based A F (fun w => s ^ d w) := by
  choose i hi using fun t : Key n => hcov (pts A s t)
  let b := Finset.univ.sup i
  have hs : s ∈ coeffSubgroup A (F b) :=
    (coeff_iff _ _ _).mpr fun t => hF (Finset.le_sup (f := i) (Finset.mem_univ t)) (hi t)
  exact ⟨b, fun w => (coeff_iff _ _ _).mp ((coeffSubgroup A (F b)).zpow_mem hs (d w))⟩

theorem based_mul {A : J →* Mat k n} {F : ℕ → Subfield k} (hF : Monotone F)
    {r u : W → J} (hr : Based A F r) (hu : Based A F u) :
    Based A F (fun w => r w * u w) := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hu
  refine ⟨max i j, fun w => (coeff_iff _ _ _).mp ?_⟩
  exact (coeffSubgroup A _).mul_mem
    ((coeff_iff _ _ _).mpr fun t => hF (le_max_left i j) (hi w t))
    ((coeff_iff _ _ _).mpr fun t => hF (le_max_right i j) (hj w t))

end WeilNormalization
end
end

section
namespace WeilNormalization

variable {Γ C : Type} [Group Γ]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [T2Space C] [TotallyDisconnectedSpace C]

/-- Removing the degree by a power of the chosen element lands in the geometric kernel. -/
theorem degree_strip (W : Subgroup Γ) (z : W) (d : W → ℤ)
    (hd : ∀ g h, d (g*h) = d g + d h) (hz : d z = 1) (w : W) :
    d (w * (z ^ d w)⁻¹) = 0 := by
  have h1 : d 1 = 0 := by
    have h := hd 1 1
    rw [one_mul] at h
    exact (add_eq_left.mp h.symm)
  have hinv (x : W) : d x⁻¹ = -d x := by
    exact eq_neg_of_add_eq_zero_left (by rw [← hd, inv_mul_cancel, h1])
  have hp (t : ℤ) : d (z ^ t) = t := by
    induction t using Int.induction_on with
    | zero => rw [zpow_zero, h1]
    | succ t ih => rw [zpow_add, zpow_one, hd, ih, hz]
    | pred t ih => rw [zpow_sub, zpow_one, hd, ih, hinv, hz, sub_eq_add_neg]
  rw [hd, hinv, hp, add_neg_cancel]

variable [TopologicalSpace Γ]

/-- The finite quotients of the graph detect the degree modulo their indices. -/
theorem degree_projection (W : Subgroup Γ) (z : W) (d : W → ℤ)
    (hd : ∀ g h, d (g*h) = d g + d h) (hz : d z = 1)
    (hnb : ∀ m : ℕ, 0 < m → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
      ∀ w : W, (w : Γ) ∈ U → (m : ℤ) ∣ d w)
    (l : W →* C) (q : C →* Γ) (hl : DenseRange l) (hq : Continuous q)
    (he : ∀ w : W, q (l w) = (w : Γ))
    (hcl : IsClosed (l '' {w : W | d w = 0})) : Function.Injective q := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : x ∈ l '' {w : W | d w = 0} := by
    by_contra hn
    have ho := hcl.isOpen_compl.preimage (continuous_const.mul continuous_id :
      Continuous (fun y : C => x * y))
    obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
      (by simpa using hn)
    let H := (V : Subgroup C)
    have hf : Finite (C ⧸ H) := H.quotient_finite_of_isOpen V.isOpen
    have hpos : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
    obtain ⟨U,hU,h1,hu⟩ := hnb _ hpos
    have ht : IsOpen {y : C | x⁻¹ * y ∈ V ∧ q y ∈ U} :=
      (V.isOpen.preimage (continuous_const.mul continuous_id :
        Continuous (fun y : C => x⁻¹ * y))).inter (hU.preimage hq)
    obtain ⟨w,hw,hq'⟩ := hl.exists_mem_open ht
      ⟨x,by rw [inv_mul_cancel]; exact V.one_mem,by rwa [hx]⟩
    rw [he] at hq'
    obtain ⟨j,hj⟩ := hu w hq'
    have hp : l (z ^ d w) ∈ H := by
      rw [map_zpow,hj,zpow_mul,zpow_natCast]
      exact H.zpow_mem (H.pow_index_mem _) j
    have hlt : x⁻¹ * l (w * (z ^ d w)⁻¹) ∈ H := by
      rw [map_mul,map_inv,← mul_assoc]
      exact H.mul_mem hw (H.inv_mem hp)
    have he' : x * (x⁻¹ * l (w * (z ^ d w)⁻¹)) ∈ (l '' {w : W | d w = 0})ᶜ := hV hlt
    rw [mul_inv_cancel_left] at he'
    exact he' ⟨_, degree_strip W z d hd hz w, rfl⟩
  obtain ⟨w,_,rfl⟩ := hmem
  rw [he] at hx
  have hw : w = 1 := Subtype.ext hx
  rw [hw,map_one]

variable [CompactSpace Γ]

theorem degree_kernel_compact (W : Subgroup Γ) (d : W → ℤ)
    (hker : IsClosed {g : Γ | ∃ x : W, d x = 0 ∧ (x : Γ) = g}) :
    IsCompact {w : W | d w = 0} := by
  rw [Subtype.isCompact_iff]
  exact hker.isCompact

variable [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
    {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [TotallyDisconnectedSpace J]

theorem extend_compact (W : Subgroup Γ) (z : W) (d : W → ℤ) (σ : W →* J)
    (hW : Dense (W : Set Γ)) (hd : ∀ g h, d (g*h) = d g + d h) (hz : d z = 1)
    (hker : IsClosed {g : Γ | ∃ x : W, d x = 0 ∧ (x : Γ) = g})
    (hnb : ∀ m : ℕ, 0 < m → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
      ∀ w : W, (w : Γ) ∈ U → (m : ℤ) ∣ d w)
    (hc : ContinuousOn σ {w : W | d w = 0})
    (hcomp : IsCompact (closure (Set.range σ))) :
    ∃ f : Γ →* J, Continuous f ∧ ∀ w : W, f (w : Γ) = σ w := by
  let φ : W →* Γ × J := W.subtype.prod σ
  let C := φ.range.topologicalClosure
  have hC : IsCompact (C : Set (Γ × J)) := by
    apply (isCompact_univ.prod hcomp).of_isClosed_subset φ.range.isClosed_topologicalClosure
    apply closure_minimal _ (isClosed_univ.prod isClosed_closure)
    rintro _ ⟨w,rfl⟩
    exact ⟨Set.mem_univ _,subset_closure ⟨w,rfl⟩⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let l : W →* C := φ.codRestrict C (fun w => φ.range.le_topologicalClosure ⟨w,rfl⟩)
  let q : C →* Γ := (MonoidHom.fst Γ J).comp C.subtype
  have he (w : W) : q (l w) = (w : Γ) := rfl
  have hq : Continuous q := continuous_fst.comp continuous_subtype_val
  have hdense : DenseRange l := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    exact Set.Subset.rfl
  have hclosed : IsClosed (l '' {w : W | d w = 0}) := by
    have hc' : ContinuousOn l {w : W | d w = 0} :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        (continuous_subtype_val.continuousOn.prodMk hc)
    exact ((degree_kernel_compact W d hker).image_of_continuousOn hc').isClosed
  have hi := degree_projection W z d hd hz hnb l q hdense hq he hclosed
  have hs : Function.Surjective q := by
    have hb : (W : Set Γ) ⊆ Set.range q := fun x hx => ⟨l ⟨x,hx⟩,rfl⟩
    have hr := closure_minimal hb (isCompact_range hq).isClosed
    exact fun x => hr (hW x)
  let e := MulEquiv.ofBijective q ⟨hi,hs⟩
  have hci : Continuous e.symm :=
    (hq.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  let f : Γ →* J := (MonoidHom.snd Γ J).comp (C.subtype.comp e.symm.toMonoidHom)
  have hf : Continuous f := continuous_snd.comp (continuous_subtype_val.comp hci)
  refine ⟨f,hf,fun w => ?_⟩
  have hw : e.symm (w : Γ) = l w := e.symm_apply_eq.mpr (he w).symm
  change (e.symm (w : Γ)).val.2 = σ w
  rw [hw]
  rfl

end WeilNormalization
end

section
namespace WeilNormalization

open Polynomial

variable {k : Type} [NontriviallyNormedField k]

/-- For unit multipliers a bounded error bounds the whole two-sided orbit. -/
theorem recurrence_bound (hna : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (c : k) (hc : ‖c‖ = 1) (f : ℤ → k)
    (hb : ∃ B : ℝ, ∀ t, ‖f (t+1) - c * f t‖ ≤ B) :
    ∃ B : ℝ, ∀ t, ‖f t‖ ≤ B := by
  obtain ⟨B, hb⟩ := hb
  refine ⟨max B ‖f 0‖, fun t => ?_⟩
  induction t using Int.induction_on with
  | zero => exact le_max_right _ _
  | succ t ih =>
    calc
      _ = ‖(f (t+1) - c * f t) + c * f t‖ := by rw [sub_add_cancel]
      _ ≤ _ := hna _ _
      _ ≤ max B ‖f 0‖ := by
        rw [norm_mul, hc, one_mul]
        exact max_le ((hb _).trans (le_max_left _ _)) ih
  | pred t ih =>
    have h := hb (-(t : ℤ) - 1)
    rw [sub_add_cancel] at h
    calc
      _ = ‖c * f (-(t : ℤ) - 1)‖ := by rw [norm_mul, hc, one_mul]
      _ = ‖f (-(t : ℤ)) + -(f (-(t : ℤ)) - c * f (-(t : ℤ) - 1))‖ := by
        rw [← sub_eq_add_neg, sub_sub_cancel]
      _ ≤ _ := hna _ _
      _ ≤ max B ‖f 0‖ := by
        rw [norm_neg]
        exact max_le ih (h.trans (le_max_left _ _))

variable {J : Type} [Group J] {n : ℕ}

/-- Discard one linear factor at a time from an annihilating polynomial. -/
theorem factored_bound (A : J →* Mat k n) (s : J)
    (hna : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (roots : Multiset k) (hu : ∀ x ∈ roots, ‖x‖ = 1) (Y : Mat k n)
    (hY : aeval (A s) (roots.map (fun c => X - C c)).prod * Y = 0)
    (i j : Fin n) : ∃ B : ℝ, ∀ t : ℤ, ‖(A (s ^ t) * Y) i j‖ ≤ B := by
  induction roots using Multiset.induction_on generalizing Y with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, Matrix.one_mul] at hY
    exact ⟨0, fun t => by simp [hY]⟩
  | @cons c roots ih =>
    let Y' := (A s - c • (1 : Mat k n)) * Y
    have hY' : aeval (A s) (roots.map (fun d => X - C d)).prod * Y' = 0 := by
      rw [Multiset.map_cons, Multiset.prod_cons, mul_comm (X - C c), map_mul, map_sub,
        aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_assoc] at hY
      exact hY
    obtain ⟨B, hb⟩ := ih (fun x hx => hu _ (Multiset.mem_cons_of_mem hx)) Y' hY'
    apply recurrence_bound hna c (hu _ (Multiset.mem_cons_self _ _))
      (fun t : ℤ => (A (s ^ t) * Y) i j)
    refine ⟨B, fun t => ?_⟩
    have h := hb t
    dsimp only [Y'] at h
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [zpow_add, zpow_one, map_mul]
    exact h

theorem power_entry_bound [IsAlgClosed k] (A : J →* Mat k n) (s : J)
    (hna : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hu : ∀ x, (A s).charpoly.eval x = 0 → ‖x‖ = 1)
    (i j : Fin n) : ∃ B : ℝ, ∀ t : ℤ, ‖A (s ^ t) i j‖ ≤ B := by
  have h : aeval (A s) ((A s).charpoly.roots.map (fun c => X - C c)).prod *
      (1 : Mat k n) = 0 := by
    rw [← (IsAlgClosed.splits (A s).charpoly).eq_prod_roots_of_monic (A s).charpoly_monic,
      Matrix.aeval_self_charpoly, Matrix.zero_mul]
  simpa only [Matrix.mul_one] using factored_bound A s hna (A s).charpoly.roots
    (fun x hx => hu _ (isRoot_of_mem_roots hx)) 1 h i j

end WeilNormalization
end

section
namespace WeilNormalization

variable {Γ k J : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [NontriviallyNormedField k] {n : ℕ}

/-- Translation on a compact group preserves the maximum of a function.
A coordinate of the orbit of an eigenvector therefore detects the norm of its eigenvalue. -/
theorem compact_eigenvalue (T : Γ →* Mat k n) (ht : Continuous T) (g : Γ)
    (x : k) (hx : (T g).charpoly.eval x = 0) : ‖x‖ = 1 := by
  rw [Matrix.eval_charpoly] at hx
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hx
  have hs : Matrix.scalar (Fin n) x = x • (1 : Mat k n) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Matrix.sub_mulVec, hs, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at he
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let b (y : Γ) := ‖(T y).mulVec v i‖
  have hb : Continuous b :=
    ((continuous_apply i).comp (ht.matrix_mulVec (continuous_const (y := v)))).norm
  have hb1 : 0 < b 1 := by simpa [b] using norm_pos_iff.mpr hi
  have hmul (y : Γ) : b (y*g) = ‖x‖ * b y := by
    dsimp only [b]
    rw [map_mul, ← Matrix.mulVec_mulVec, ← he, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, norm_mul]
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hb.continuousOn
  have hmax (y : Γ) : b y ≤ b z := hz (Set.mem_univ y)
  have hpos : 0 < b z := hb1.trans_le (hmax 1)
  have hfix : ‖x‖ * b z = b z := by
    refine le_antisymm ((hmul z).symm.trans_le (hmax _)) ?_
    calc
      b z = b (z * g⁻¹ * g) := by rw [inv_mul_cancel_right]
      _ = ‖x‖ * b (z * g⁻¹) := hmul _
      _ ≤ ‖x‖ * b z := mul_le_mul_of_nonneg_left (hmax _) (norm_nonneg _)
  exact mul_right_cancel₀ hpos.ne' (hfix.trans (one_mul _).symm)

theorem unit_of_extension [Group J] [TopologicalSpace J]
    (W : Subgroup Γ) (z : W) (d : W → ℤ) (A : J →* Mat k n) (s : J)
    (hz : d z = 1) (hemb : Topology.IsClosedEmbedding (pts A))
    (hu : ∃ u : Γ →* J, Continuous u ∧ ∀ w : W, u (w : Γ) = s ^ d w) :
    ∀ x, (A s).charpoly.eval x = 0 → ‖x‖ = 1 := by
  obtain ⟨u, hc, hr⟩ := hu
  have hA : Continuous A := continuous_matrix fun i j =>
    (continuous_apply (true, i, j)).comp hemb.continuous
  have he : (A.comp u) (z : Γ) = A s := by rw [MonoidHom.comp_apply, hr, hz, zpow_one]
  rw [← he]
  exact compact_eigenvalue (A.comp u) (hA.comp hc) z

end WeilNormalization
end

section
namespace WeilNormalization

open scoped Pointwise

variable {Γ J k : Type} [Group J] [TopologicalSpace J]
    [NontriviallyNormedField k] {n : ℕ}

theorem pts_disconnected (A : J →* Mat k n)
    (hemb : Topology.IsClosedEmbedding (pts A))
    (hna : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) : TotallyDisconnectedSpace J := by
  have : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hna
  refine ⟨fun s _ hs x hx y hy => hemb.injective ?_⟩
  funext a
  have hc := (continuous_apply a).comp hemb.continuous
  exact (hs.image _ hc.continuousOn).subsingleton ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

theorem pts_powers_compact [IsAlgClosed k] (A : J →* Mat k n) (s : J) (K : Subfield k)
    (hemb : Topology.IsClosedEmbedding (pts A))
    (hna : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hK : ∀ t : ℝ, IsCompact {x : k | x ∈ K ∧ ‖x‖ ≤ t})
    (hc : ∀ (t : ℤ) a, pts A (s ^ t) a ∈ K)
    (hu : ∀ x, (A s).charpoly.eval x = 0 → ‖x‖ = 1) :
    ∃ C : Set J, IsCompact C ∧ ∀ t : ℤ, s ^ t ∈ C := by
  choose B hb using power_entry_bound A s hna hu
  let U (a : Key n) := {x : k | x ∈ K ∧ ‖x‖ ≤ B a.2.1 a.2.2}
  have hU : IsCompact {y : Key n → k | ∀ a, y a ∈ U a} :=
    isCompact_pi_infinite fun a => hK _
  refine ⟨_, hemb.isCompact_preimage hU, fun t a => ⟨hc t a, ?_⟩⟩
  rcases a with ⟨b,i,j⟩
  cases b
  · change ‖A ((s ^ t)⁻¹) i j‖ ≤ B i j
    rw [← zpow_neg]
    exact hb i j _
  · exact hb i j t

variable [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [IsTopologicalGroup J] [T2Space J]

theorem degree_image_compact (W : Subgroup Γ) (z : W) (d : W → ℤ) (σ : W →* J)
    (hd : ∀ g h, d (g*h) = d g + d h) (hz : d z = 1)
    (hker : IsClosed {g : Γ | ∃ x : W, d x = 0 ∧ (x : Γ) = g})
    (hc : ContinuousOn σ {w : W | d w = 0})
    (hp : ∃ C : Set J, IsCompact C ∧ ∀ t : ℤ, σ z ^ t ∈ C) :
    IsCompact (closure (Set.range σ)) := by
  obtain ⟨C, hC, hp⟩ := hp
  have hk := (degree_kernel_compact W d hker).image_of_continuousOn hc
  refine (hk.mul hC).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hk.mul hC).isClosed)
  rintro _ ⟨w, rfl⟩
  refine ⟨_, ⟨_, degree_strip W z d hd hz w, rfl⟩, _, hp (d w), ?_⟩
  rw [map_mul, map_inv, map_zpow]
  exact inv_mul_cancel_right _ _


/-- Extend from the dense Weil subgroup without enlarging the field of coefficients. -/
theorem extend_sigma [IsTopologicalGroup Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
    [IsAlgClosed k] (W : Subgroup Γ) (z : W) (d : W → ℤ) (σ : W →* J)
    (A : J →* Mat k n) (F : ℕ → Subfield k)
    (hW : Dense (W : Set Γ)) (hd : ∀ g h, d (g*h) = d g + d h) (hz : d z = 1)
    (hker : IsClosed {g : Γ | ∃ x : W, d x = 0 ∧ (x : Γ) = g})
    (hnb : ∀ m : ℕ, 0 < m → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
      ∀ w : W, (w : Γ) ∈ U → (m : ℤ) ∣ d w)
    (hc : ContinuousOn σ {w : W | d w = 0})
    (hemb : Topology.IsClosedEmbedding (pts A))
    (hna : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hF : ∀ i, IsClosed (F i : Set k) ∧
      ∀ t : ℝ, IsCompact {x : k | x ∈ F i ∧ ‖x‖ ≤ t})
    (hcoeff : ∃ i, ∀ g a, pts A (σ g) a ∈ F i)
    (hunit : ∀ x, (A (σ z)).charpoly.eval x = 0 → ‖x‖ = 1) :
    ∃ f : Γ →* J, Continuous f ∧ (∃ i, ∀ g a, pts A (f g) a ∈ F i) ∧
      ∀ w : W, f (w : Γ) = σ w := by
  obtain ⟨i, hi⟩ := hcoeff
  have : TotallyDisconnectedSpace J := pts_disconnected A hemb hna
  have hp := pts_powers_compact A (σ z) (F i) hemb hna (hF i).2
    (fun t a => by rw [← map_zpow]; exact hi _ _) hunit
  have hcomp := degree_image_compact W z d σ hd hz hker hc hp
  obtain ⟨f, hf, hr⟩ := extend_compact W z d σ hW hd hz hker hnb hc hcomp
  refine ⟨f, hf, ⟨i, fun g a => ?_⟩, hr⟩
  have hclosed : IsClosed {g : Γ | pts A (f g) a ∈ F i} :=
    (hF i).1.preimage ((continuous_apply a).comp (hemb.continuous.comp hf))
  refine closure_minimal ?_ hclosed (hW g)
  intro y hy
  change pts A (f (↑(⟨y, hy⟩ : W) : Γ)) a ∈ F i
  rw [hr]
  exact hi _ _

end WeilNormalization
end

section
namespace WeilNormalization

variable {Γ J : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]

/-- Multiplicativity on the dense subgroup suffices for a continuous map. -/
theorem dense_hom_extension (W : Subgroup Γ) (τ : W →* J) (hW : Dense (W : Set Γ))
    (v : Γ → J) (hv : Continuous v) (hr : ∀ w : W, v (w : Γ) = τ w) :
    ∃ u : Γ →* J, Continuous u ∧ ∀ w : W, u (w : Γ) = τ w := by
  have hd : DenseRange (Subtype.val : W → Γ) := by
    rw [DenseRange, Subtype.range_coe]
    exact hW
  have hm : (fun p : Γ × Γ => v (p.1 * p.2)) = (fun p : Γ × Γ => v p.1 * v p.2) := by
    refine (hd.prodMap hd).equalizer (hv.comp continuous_mul)
      ((hv.comp continuous_fst).mul (hv.comp continuous_snd)) ?_
    funext p
    change v (↑(p.1 * p.2) : Γ) = v (p.1 : Γ) * v (p.2 : Γ)
    rw [hr, hr, hr, map_mul]
  have h1 : v 1 = 1 := (hr 1).trans (map_one τ)
  exact ⟨⟨⟨v, h1⟩, fun x y => congrFun hm (x,y)⟩, hv, hr⟩

theorem factor_extension (W : Subgroup Γ) (f : Γ →* J) (ρ τ : W →* J)
    (hW : Dense (W : Set Γ)) (hf : Continuous f)
    (he : ∀ w : W, ρ w = τ w * f (w : Γ)) :
    (∃ r : Γ →* J, Continuous r ∧ ∀ g : W, r (g : Γ) = ρ g) ↔
      ∃ u : Γ →* J, Continuous u ∧ ∀ g : W, u (g : Γ) = τ g := by
  constructor
  · rintro ⟨r, hr, hw⟩
    refine dense_hom_extension W τ hW (fun g => r g * (f g)⁻¹) (hr.mul hf.inv) fun w => ?_
    rw [hw, he, mul_inv_cancel_right]
  · rintro ⟨u, hu, hw⟩
    refine dense_hom_extension W ρ hW (fun g => u g * f g) (hu.mul hf) fun w => ?_
    rw [hw, he]

end WeilNormalization
end
