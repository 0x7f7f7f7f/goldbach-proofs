import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Representations
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Closure

/- 用特征向量生成的循环子空间证明特征值模长为一。仅用核的紧性与子表示的行列式条件，不要求有指定次数的闭点。 -/

section
noncomputable section
namespace WeilNormalization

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

variable {k W : Type} [NontriviallyNormedField k] [Group W] {n l : ℕ}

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

theorem unit_of_rescaled_bounds (x : k) (hx : x ≠ 0) {m : ℕ} (hm : 0 < m)
    {B : ℝ} (h : ∀ a : ℤ, ‖(x ^ a)⁻¹ ^ m‖ ≤ B) : ‖x‖ = 1 := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt B (one_lt_pow₀ hlt hm.ne')
    have hh := h (-(b : ℤ))
    rw [zpow_neg, inv_inv, zpow_natCast, norm_pow, norm_pow, ← pow_mul, mul_comm,
      pow_mul] at hh
    exact hb.not_ge hh
  · by_contra! hlt
    have hi : 1 < ‖x⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hx)).mpr hlt
    obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt B (one_lt_pow₀ hi hm.ne')
    have hh := h (b : ℤ)
    rw [zpow_natCast, ← inv_pow, norm_pow, norm_pow, ← pow_mul, mul_comm,
      pow_mul] at hh
    exact hb.not_ge hh

theorem unit_of_compact_rescaling (U : W →* Mat k l) (hl : 0 < l) (hU : fd U)
    (z : W) (x : k) (hx : x ≠ 0)
    (h : InCompact (fun a : ℤ => (x ^ a)⁻¹ • U (z ^ a))) : ‖x‖ = 1 := by
  obtain ⟨e,he,hdet⟩ := hU
  have hc : Continuous (fun M : Mat k l => ‖M.det ^ e‖) :=
    (continuous_id.matrix_det.pow e).norm
  obtain ⟨K,hK,hb⟩ := h.image hc
  obtain ⟨B,hB⟩ := hK.bddAbove
  apply unit_of_rescaled_bounds x hx (Nat.mul_pos hl he) (B := B)
  intro a
  have hm := hB (hb a)
  dsimp only at hm
  rw [Matrix.det_smul, Fintype.card_fin, mul_pow, hdet, mul_one, ← pow_mul] at hm
  exact hm

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
variable {k W : Type} [NontriviallyNormedField k] [Group W] {n : ℕ}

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

/-- No Frobenius element or closed point is needed: compactness on the geometric
kernel and finite determinants on invariant subspaces suffice. -/
theorem unit_of_geometric_compact (R : W →* Mat k n) (d : W → ℤ)
    (hd : ∀ u v, d (u * v) = d u + d v)
    (hK : IsCompact (R '' {w | d w = 0}))
    (hfd : ∀ (l : ℕ) (u : W →* Mat k l) (i : Matrix (Fin n) (Fin l) k),
      Function.Injective i.mulVec → (∀ w, i * u w = R w * i) → fd u)
    (z : W) (x : k) (hx : (R z).charpoly.eval x = 0) : ‖x‖ = 1 := by
  obtain ⟨v,hv,he⟩ := (root_mulVec _ _).mp hx
  obtain ⟨hx0,hp⟩ := zpow_eigenvector R v z x hv he
  obtain ⟨l,u,i,hi,hu,hr⟩ := embed_stable R _ (cyclic_stable R v)
  have hl : 0 < l := by
    by_contra! h
    have hh : v ∈ LinearMap.range i.toLin' := by
      rw [hr]
      exact Submodule.subset_span ⟨1,by simp only [map_one, Matrix.one_mulVec]⟩
    obtain ⟨y,hy⟩ := hh
    have hy0 : y = 0 := funext fun j => False.elim ((Nat.not_lt.mpr h) (Nat.zero_le _ |>.trans_lt j.isLt))
    rw [hy0, map_zero] at hy
    exact hv hy.symm
  apply unit_of_compact_rescaling u hl (hfd l u i hi hu) z x hx0
  apply compact_restriction R u i hi hu
  rw [hr]
  exact cyclic_compact R d hd hK v z x hp

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
variable {J Γ W : Type} [Group J] [Group Γ] [Group W] {n m : ℕ}

section
variable {k : Type} [Field k] {A : J →* Mat k n} {D : Subgroup J}

/-- Finite determinant for every invariant subspace, without irreducibility. -/
theorem all_sub_fd (f : Γ →* J) (r : J →* Mat k m) (hr : alg A r)
    (hfin : HasFiniteComponents A) (hd : der D = D) (hc : conn (zar A (Set.range f)) = D) :
    ∀ (l : ℕ) (u : Γ →* Mat k l) (i : Matrix (Fin m) (Fin l) k),
      Function.Injective i.mulVec → (∀ g, i * u g = r (f g) * i) → fd u := by
  have hf := hfin.range f
  rw [hc] at hf
  exact sub_fd f r (hc.ge.trans (conn_sub _)) hd (fi_pow hf)
    (subset_zar _ (f.range : Set J)) (stable_zar hr)

theorem all_compl [CharZero k] (f : Γ →* J) (r : J →* Mat k m) (hr : alg A r)
    (hfin : HasFiniteComponents A) (hc : conn (zar A (Set.range f)) = D)
    (hD : ∀ P, stable r D P → ∃ Q, stable r D Q ∧ IsCompl P Q) :
    ∀ P, stable r f.range P → ∃ Q, stable r f.range Q ∧ IsCompl P Q := by
  have hf := hfin.range f
  rw [hc] at hf
  exact range_compl f r (hc.ge.trans (conn_sub _)) hf
    (subset_zar _ (f.range : Set J)) (stable_zar hr) hD

theorem weight_formula (r : J →* Mat k m) (f : Γ →* J) (W : Subgroup Γ)
    (ρ : W →* J) (d : W → ℤ) {S : Subgroup J} (s : S)
    (hs : ∀ a ∈ S, ∀ x : J, Commute a x)
    (he : ∀ w : W, ρ w = (s : J) ^ d w * f (w : Γ))
    (χ : S →* kˣ) (x : Fin m → k) (hx : ∀ a : S, (r a).mulVec x = (χ a : k) • x) (w : W) :
    (r (ρ w)).mulVec x = ((χ s : k) ^ d w) • (r (f (w : Γ))).mulVec x := by
  have hw : (r ((s : J) ^ d w)).mulVec x = ((χ s : k) ^ d w) • x := by
    simpa only [Subgroup.coe_zpow, map_zpow, Units.val_zpow_eq_zpow_val] using hx (s ^ d w)
  rw [he, ((hs s s.property (f w)).zpow_left (d w)).eq, map_mul, ← Matrix.mulVec_mulVec,
    hw, Matrix.mulVec_smul]

end

variable {k : Type} [NontriviallyNormedField k] [TopologicalSpace J] [TopologicalSpace W]
  {A : J →* Mat k n} {D : Subgroup J}

theorem normalized_unit (ψ : W →* J) (d : W → ℤ)
    (hd : ∀ u v, d (u*v) = d u + d v)
    (hK : IsCompact {w | d w = 0}) (hc : ContinuousOn ψ {w | d w = 0})
    (hA : Continuous (pts A)) (hfin : HasFiniteComponents A) (hD : der D = D)
    (hψ : conn (zar A (Set.range ψ)) = D) (z : W) :
    ∀ x, (A (ψ z)).charpoly.eval x = 0 → ‖x‖ = 1 := by
  have hcomp : ContinuousOn (A.comp ψ) {w | d w = 0} :=
    (alg_continuous hA (alg_self A)).comp_continuousOn hc
  exact unit_of_geometric_compact (A.comp ψ) d hd (hK.image_of_continuousOn hcomp)
    (all_sub_fd ψ A (alg_self A) hfin hD hψ) z

end WeilNormalization
end
end
