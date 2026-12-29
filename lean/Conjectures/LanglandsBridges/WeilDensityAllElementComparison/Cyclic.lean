import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Instances.Matrix

/- 特征向量的循环子空间。按特征值缩放后，利用交换子在次数核中证明双向幂相对紧。 -/

section
noncomputable section
namespace WeilDensityComparison.Cyclic
abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

section
variable {k Γ : Type} [Field k] [Group Γ] {m l : ℕ}

theorem embedding_left {i : Matrix (Fin m) (Fin l) k} (hi : Function.Injective i.mulVec) :
    ∃ t : Matrix (Fin l) (Fin m) k, t * i = 1 := by
  obtain ⟨q,hq⟩ := i.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.toMatrix' q, ?_⟩
  have h := congrArg LinearMap.toMatrix' hq
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h

theorem embedding_cancel {i : Matrix (Fin m) (Fin l) k} (hi : Function.Injective i.mulVec)
    {A B : Mat k l} (h : i * A = i * B) : A = B := by
  obtain ⟨t,ht⟩ := embedding_left hi
  have he := congrArg (t * ·) h
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.one_mul, Matrix.one_mul] at he

theorem restrict_embedding (R : Γ →* Mat k m) (i : Matrix (Fin m) (Fin l) k)
    (hi : Function.Injective i.mulVec)
    (hs : ∀ g, ∀ x ∈ LinearMap.range i.toLin', (R g).mulVec x ∈ LinearMap.range i.toLin') :
    ∃ u : Γ →* Mat k l, ∀ g, i * u g = R g * i := by
  obtain ⟨t,ht⟩ := embedding_left hi
  let U (g : Γ) := t * (R g * i)
  have hU (g : Γ) : i * U g = R g * i := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨w,hw⟩ := hs g (i.mulVec v) ⟨v,rfl⟩
    change i.mulVec w = (R g).mulVec (i.mulVec v) at hw
    unfold U
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hw, Matrix.mulVec_mulVec w t i, ht, Matrix.one_mulVec]
  refine ⟨{ toFun := U, map_one' := ?_, map_mul' := ?_ }, hU⟩
  · apply embedding_cancel hi
    rw [hU, map_one, Matrix.one_mul, Matrix.mul_one]
  · intro g h
    apply embedding_cancel hi
    rw [hU, map_mul, ← Matrix.mul_assoc i, hU, Matrix.mul_assoc (R g) i, hU, Matrix.mul_assoc]

theorem embed_stable (R : Γ →* Mat k m) (P : Submodule k (Fin m → k))
    (hP : ∀ g, ∀ x ∈ P, (R g).mulVec x ∈ P) :
    ∃ (l : ℕ) (u : Γ →* Mat k l) (i : Matrix (Fin m) (Fin l) k),
      Function.Injective i.mulVec ∧ (∀ g, i * u g = R g * i) ∧ LinearMap.range i.toLin' = P := by
  let L := Module.finrank k P
  let e : (Fin L → k) ≃ₗ[k] P := (Module.finBasis k P).equivFun.symm
  let i := LinearMap.toMatrix' (P.subtype.comp e.toLinearMap)
  have he (x) : i.mulVec x = (e x : Fin m → k) := LinearMap.toMatrix'_mulVec _ x
  have hi : Function.Injective i.mulVec := by
    intro x y h
    exact e.injective (Subtype.ext ((he x).symm.trans (h.trans (he y))))
  have hr : LinearMap.range i.toLin' = P := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [Matrix.toLin'_apply, he]
      exact (e x).property
    · intro v hv
      obtain ⟨x,hx⟩ := e.surjective ⟨v,hv⟩
      exact ⟨x, (he x).trans (congrArg Subtype.val hx)⟩
  obtain ⟨u,hu⟩ := restrict_embedding R i hi (by rw [hr]; exact hP)
  exact ⟨L,u,i,hi,hu,hr⟩

end
section
def InCompact {X : Type} [TopologicalSpace X] (f : ℤ → X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ a, f a ∈ K

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem InCompact.image {f : ℤ → X} (hf : InCompact f) {u : X → Y} (hu : Continuous u) :
    InCompact (fun a => u (f a)) := by
  obtain ⟨K,hK,h⟩ := hf
  exact ⟨_,hK.image hu,fun a => ⟨_,h a,rfl⟩⟩

theorem InCompact.sum [Add X] [ContinuousAdd X] {f g : ℤ → X}
    (hf : InCompact f) (hg : InCompact g) : InCompact (fun a => f a + g a) := by
  obtain ⟨K,hK,h⟩ := hf
  obtain ⟨L,hL,h'⟩ := hg
  exact ⟨_,(hK.prod hL).image (continuous_fst.add continuous_snd),
    fun a => ⟨(f a,g a),⟨h a,h' a⟩,rfl⟩⟩

variable {k W : Type} [NormedField k] [Group W] {n l : ℕ}

theorem columns_compact (T : ℤ → Mat k l)
    (hT : ∀ j, InCompact (fun a => (T a).mulVec (Pi.single j 1))) : InCompact T := by
  choose K hK h using hT
  let u (f : Fin l → Fin l → k) : Mat k l := Matrix.of (fun i j => f j i)
  have hu : Continuous u := continuous_matrix fun i j => continuous_apply_apply j i
  have hC : IsCompact {f : Fin l → Fin l → k | ∀ j, f j ∈ K j} :=
    isCompact_pi_infinite hK
  refine ⟨_,hC.image hu,fun a => ⟨(T a).col,?_,rfl⟩⟩
  intro j
  rw [← Matrix.mulVec_single_one]
  exact h j a

/-- Relative compactness of a rescaled orbit on a subspace passes to the
corresponding matrices in any choice of basis. -/
theorem compact_restriction (R : W →* Mat k n) (U : W →* Mat k l)
    (i : Matrix (Fin n) (Fin l) k) (hi : Function.Injective i.mulVec)
    (he : ∀ w, i * U w = R w * i) (w : ℤ → W) (c : ℤ → k)
    (hc : ∀ y ∈ LinearMap.range i.toLin',
      InCompact (fun a => c a • (R (w a)).mulVec y)) :
    InCompact (fun a => c a • U (w a)) := by
  obtain ⟨t,ht⟩ := embedding_left hi
  apply columns_compact
  intro j
  let v : Fin l → k := Pi.single j 1
  have h := hc (i.mulVec v) ⟨v,rfl⟩
  have hcont : Continuous (fun y => t.mulVec y) := continuous_const.matrix_mulVec continuous_id
  have hq := h.image hcont
  have hr (a : ℤ) : t.mulVec (c a • (R (w a)).mulVec (i.mulVec v)) =
      (c a • U (w a)).mulVec v := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec v (R (w a)) i, ← he, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ht, Matrix.one_mul, Matrix.smul_mulVec]
  simp only [hr] at hq
  exact hq

end
section
theorem deg_comm {W : Type} [Group W] {d : W → ℤ} (hd : ∀ u v, d (u * v) = d u + d v)
    (u v : W) : d (u * v * u⁻¹ * v⁻¹) = 0 := by
  have h1 : d 1 = 0 := by
    have h := hd 1 1
    rw [one_mul] at h
    exact add_eq_left.mp h.symm
  have hi (w : W) : d w⁻¹ = -d w :=
    eq_neg_of_add_eq_zero_left (by rw [← hd, inv_mul_cancel, h1])
  rw [hd, hd, hd, hi, hi]
  omega

variable {k W : Type} [NormedField k] [Group W] {n : ℕ}

def cyclicSpace (R : W →* Mat k n) (v : Fin n → k) : Submodule k (Fin n → k) :=
  Submodule.span k (Set.range fun w => (R w).mulVec v)

theorem cyclic_stable (R : W →* Mat k n) (v : Fin n → k) :
    ∀ w, ∀ y ∈ cyclicSpace R v, (R w).mulVec y ∈ cyclicSpace R v := by
  intro w y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨w * g, by simp only [map_mul, Matrix.mulVec_mulVec]⟩
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha

theorem zpow_eigenvector (R : W →* Mat k n) (v : Fin n → k) (z : W) (x : k)
    (hv : v ≠ 0) (he : (R z).mulVec v = x • v) :
    x ≠ 0 ∧ ∀ a : ℤ, (R (z ^ a)).mulVec v = x ^ a • v := by
  have h : x • (R z⁻¹).mulVec v = v := by
    rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel,
      map_one, Matrix.one_mulVec]
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,zero_smul] at h
    exact hv h.symm
  have hi : (R z⁻¹).mulVec v = x⁻¹ • v := by
    exact (inv_smul_smul₀ hx _).symm.trans (congrArg (x⁻¹ • ·) h)
  refine ⟨hx,fun a => ?_⟩
  induction a using Int.induction_on with
  | zero => rw [zpow_zero,map_one,Matrix.one_mulVec,zpow_zero,one_smul]
  | succ a ih =>
    rw [zpow_add, zpow_one, map_mul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, ih,
      smul_smul, mul_comm, zpow_add₀ hx, zpow_one]
  | pred a ih =>
    rw [zpow_sub, zpow_one, map_mul, ← Matrix.mulVec_mulVec, hi, Matrix.mulVec_smul, ih,
      smul_smul, mul_comm, zpow_sub₀ hx, zpow_one, div_eq_mul_inv]

/-- Conjugating any group element by a degree power changes it by an element
of the compact kernel. On the cyclic space the entire rescaled orbit is bounded. -/
theorem cyclic_compact (R : W →* Mat k n) (d : W → ℤ)
    (hd : ∀ u v, d (u * v) = d u + d v)
    (hK : IsCompact (R '' {w | d w = 0}))
    (v : Fin n → k) (z : W) (x : k)
    (hp : ∀ a : ℤ, (R (z ^ a)).mulVec v = x ^ a • v)
    (y : Fin n → k) (hy : y ∈ cyclicSpace R v) :
    InCompact (fun a : ℤ => (x ^ a)⁻¹ • (R (z ^ a)).mulVec y) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w,rfl⟩ := hy
    have hc : Continuous (fun M : Mat k n => M.mulVec ((R w).mulVec v)) :=
      continuous_id.matrix_mulVec continuous_const
    refine ⟨_, hK.image hc, fun a => ⟨_, ⟨_,deg_comm hd (z ^ a) w,rfl⟩,?_⟩⟩
    dsimp only
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel_right, map_mul, ← Matrix.mulVec_mulVec,
      ← zpow_neg, hp, zpow_neg, Matrix.mulVec_smul, map_mul, Matrix.mulVec_mulVec]
  | zero =>
    exact ⟨{0},isCompact_singleton,fun a => by simp⟩
  | add u w _ _ hu hw =>
    simp only [Matrix.mulVec_add, smul_add]
    exact hu.sum hw
  | smul c u _ hu =>
    have he (a : ℤ) : (x ^ a)⁻¹ • (R (z ^ a)).mulVec (c • u) =
        c • ((x ^ a)⁻¹ • (R (z ^ a)).mulVec u) := by
      rw [Matrix.mulVec_smul, smul_comm]
    simp only [he]
    exact hu.image (u := fun y => c • y) (continuous_pi fun j => (continuous_const (y := c)).mul (continuous_apply j))

end
end WeilDensityComparison.Cyclic
end
end
